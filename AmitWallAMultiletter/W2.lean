/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitWallAMultiletter.Defs
import AmitWallAMultiletter.N0
import AmitWallAMultiletter.W0
import AmitWallAMultiletter.W1
import AmitWallAMultiletter.W3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem W2, Corollary W2.1 (Companion Paper Theorem 3), and Corollary W3.1 (Companion Paper Theorem 2)

Proves:
- `theorem_W2`: power-letter quotient bound, for a normalization with `p ∣ n` and `q₁ ≥ 1`, when
  `r ≥ 1` (trivially `0 ≤ RHS` when `ρ_{q₁} = 0`).
- `theorem_T2_cor_W2_1`: `N_{w, G}(1) ≥ |G|^{k - 1}` when `r ≥ 1` and some normalization of `w`
  has `q₁ ≥ r`.
- `theorem_T1_cor_W3_1`: `N_{w, G}(1) ≥ |G|^{k - 1}` when `r ≥ 3` and some normalization of `w`
  has `q₁ ≥ r - 1`.

All three are for every prime `p ≥ 2`, every finite class-≤3 `p`-group `G` with
`r = dim_{𝔽_p}(D / D^p)`, and words `w ∈ F_k` with `k ≥ 1`.

All-integer Hall collection is proved for class-≤2 groups (applied in `G / D`), while the map
`f : V[p] → (W / U)[p]` stays under `p ∣ n`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

namespace AmitWallAMultiletter

universe u v w

/-! ### Coprime Powers in `p`-Groups and Additive Counting Helpers -/

private lemma subgroup_coe_list_prod {G : Type*} [Group G] {H : Subgroup G} (L : List H) :
    (L.prod : G) = (L.map Subtype.val).prod := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

private def mkD {G : Type u} [Group G] (hclass : gamma4 G = ⊥) (x : G) (hx : x ∈ gamma3 G) :
    DQuot G hclass := ⟨x, hx⟩

private def valD {G : Type u} [Group G] {hclass : gamma4 G = ⊥} (d : DQuot G hclass) : G := d.1

private lemma valD_mem {G : Type u} [Group G] {hclass : gamma4 G = ⊥} (d : DQuot G hclass) :
    valD d ∈ gamma3 G := d.2

private lemma valD_mkD {G : Type u} [Group G] (hclass : gamma4 G = ⊥) (x : G) (hx : x ∈ gamma3 G) :
    valD (mkD hclass x hx) = x := rfl

private lemma extD {G : Type u} [Group G] {hclass : gamma4 G = ⊥} {a b : DQuot G hclass}
    (h : valD a = valD b) : a = b := Subtype.ext h

private lemma valD_one {G : Type u} [Group G] {hclass : gamma4 G = ⊥} :
    valD (1 : DQuot G hclass) = 1 := rfl

private lemma valD_mul {G : Type u} [Group G] {hclass : gamma4 G = ⊥} (a b : DQuot G hclass) :
    valD (a * b) = valD a * valD b := rfl

private lemma valD_inv {G : Type u} [Group G] {hclass : gamma4 G = ⊥} (a : DQuot G hclass) :
    valD a⁻¹ = (valD a)⁻¹ := rfl

private lemma valD_zpow {G : Type u} [Group G] {hclass : gamma4 G = ⊥} (a : DQuot G hclass) (n : ℤ) :
    valD (a ^ n) = valD a ^ n := by
  let φ : DQuot G hclass →* G := { toFun := valD, map_one' := valD_one, map_mul' := valD_mul }
  exact map_zpow φ a n

private lemma valD_list_prod {G : Type u} [Group G] {hclass : gamma4 G = ⊥} (L : List (DQuot G hclass)) :
    valD L.prod = (L.map valD).prod := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.prod_cons, valD_mul, ih, List.map_cons, List.prod_cons]

private lemma isCoprime_int_pow {p : ℕ} [hp : Fact p.Prime] {n : ℤ} (hnd : ¬ (p : ℤ) ∣ n)
    (m : ℕ) : IsCoprime n ((p : ℤ) ^ m) := by
  have hnd' : ¬ p ∣ n.natAbs := fun h => hnd (Int.ofNat_dvd_left.mpr h)
  have hcop_nat : Nat.Coprime n.natAbs p := (hp.out.coprime_iff_not_dvd.mpr hnd').symm
  have hgcd : Int.gcd n (p : ℤ) = 1 := by simpa [Int.gcd] using hcop_nat
  have hcop : IsCoprime n (p : ℤ) := by
    refine ⟨Int.gcdA n (p : ℤ), Int.gcdB n (p : ℤ), ?_⟩
    have h := Int.gcd_eq_gcd_ab n (p : ℤ)
    rw [hgcd, Nat.cast_one] at h
    linarith
  exact hcop.pow_right

private lemma isPGroup_eq_one_of_zpow_eq_one {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hpG : IsPGroup p G) {n : ℤ} (hnd : ¬ (p : ℤ) ∣ n) {x : G} (hx : x ^ n = 1) : x = 1 := by
  obtain ⟨m, hm⟩ := hpG x
  obtain ⟨a, b, hab⟩ := isCoprime_int_pow hnd m
  have hpm : x ^ ((p : ℤ) ^ m) = 1 := by
    rw [show ((p : ℤ) ^ m) = ((p ^ m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, hm]
  calc x = x ^ (1 : ℤ) := (zpow_one x).symm
    _ = x ^ (a * n + b * (p : ℤ) ^ m) := by rw [hab]
    _ = (x ^ n) ^ a * (x ^ ((p : ℤ) ^ m)) ^ b := by
        rw [zpow_add, mul_comm a n, mul_comm b, zpow_mul, zpow_mul]
    _ = 1 := by rw [hx, hpm, one_zpow, one_zpow, mul_one]

private lemma isPGroup_mem_of_zpow_mem {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hpG : IsPGroup p G) {n : ℤ} (hnd : ¬ (p : ℤ) ∣ n) {H : Subgroup G} {x : G}
    (hx : x ^ n ∈ H) : x ∈ H := by
  obtain ⟨m, hm⟩ := hpG x
  obtain ⟨a, b, hab⟩ := isCoprime_int_pow hnd m
  have hpm : x ^ ((p : ℤ) ^ m) = 1 := by
    rw [show ((p : ℤ) ^ m) = ((p ^ m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, hm]
  have heq : x = (x ^ n) ^ a * (x ^ ((p : ℤ) ^ m)) ^ b := by
    calc x = x ^ (1 : ℤ) := (zpow_one x).symm
      _ = x ^ (a * n + b * (p : ℤ) ^ m) := by rw [hab]
      _ = (x ^ n) ^ a * (x ^ ((p : ℤ) ^ m)) ^ b := by
          rw [zpow_add, mul_comm a n, mul_comm b, zpow_mul, zpow_mul]
  rw [heq, hpm, one_zpow, mul_one]
  exact H.zpow_mem hx a

private lemma natCard_domain_eq_range_mul_ker_add {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] (f : A →+ B) (hf : Function.Surjective f) :
    Nat.card A = Nat.card B * Nat.card f.ker := by
  let fm : Multiplicative A →* Multiplicative B :=
    { toFun := fun x => Multiplicative.ofAdd (f (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have hfm : Function.Surjective fm := fun y => by
    obtain ⟨x, hx⟩ := hf (Multiplicative.toAdd y)
    exact ⟨Multiplicative.ofAdd x, Multiplicative.toAdd.injective (by simpa [fm] using hx)⟩
  have h := natCard_domain_eq_range_mul_ker fm hfm
  have cA : Nat.card (Multiplicative A) = Nat.card A := Nat.card_congr Multiplicative.toAdd
  have cB : Nat.card (Multiplicative B) = Nat.card B := Nat.card_congr Multiplicative.toAdd
  have cK : Nat.card fm.ker = Nat.card f.ker := by
    apply Nat.card_congr
    refine
      { toFun := fun x => ⟨Multiplicative.toAdd x.1,
          AddMonoidHom.mem_ker.mpr (Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp x.2))⟩
        invFun := fun x => ⟨Multiplicative.ofAdd x.1,
          MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd (AddMonoidHom.mem_ker.mp x.2))⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  rwa [cA, cB, cK] at h

private lemma natCard_pTors_eq_modP (p : ℕ) {M : Type u} [AddCommGroup M] [Finite M] :
    Nat.card (pTorsSub p M) = Nat.card (ModP p M) := by
  let f : M →+ pMulSub p M := (mulNatHom p M).rangeRestrict
  have hf : Function.Surjective f := (mulNatHom p M).rangeRestrict_surjective
  have hkerf : Nat.card f.ker = Nat.card (pTorsSub p M) := by
    apply Nat.card_congr
    refine
      { toFun := fun x => ⟨x.1, by
          have hx := AddMonoidHom.mem_ker.mp x.2
          exact AddMonoidHom.mem_ker.mpr (congrArg Subtype.val hx)⟩
        invFun := fun x => ⟨x.1, by
          exact AddMonoidHom.mem_ker.mpr (Subtype.ext (AddMonoidHom.mem_ker.mp x.2))⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  have h1 := natCard_domain_eq_range_mul_ker_add f hf
  rw [hkerf] at h1
  let q : M →+ M ⧸ pMulSub p M := QuotientAddGroup.mk' (pMulSub p M)
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective _
  have hkerq : Nat.card q.ker = Nat.card (pMulSub p M) := by
    dsimp only [q]; rw [QuotientAddGroup.ker_mk']
  have h2 := natCard_domain_eq_range_mul_ker_add q hq
  rw [hkerq] at h2
  change Nat.card M = Nat.card (ModP p M) * Nat.card (pMulSub p M) at h2
  have hpos : 0 < Nat.card (pMulSub p M) := natCard_pos_of_nonempty
  nlinarith

private lemma natCard_vTors_eq (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G] :
    Nat.card (pTorsSub p (VQuot G)) = p ^ vRank p G := by
  haveI : Finite (VQuot G) := finite_VQuot G
  haveI : Finite (V1 p G) := finite_V1 p G
  rw [natCard_pTors_eq_modP, natCard_eq_pow_finrank p]
  rfl

private lemma finrank_vTors_eq (p : ℕ) [hp : Fact p.Prime] (G : Type u) [Group G] [Finite G]
    (hmod : Module (ZMod p) (pTorsSub p (VQuot G))) :
    @Module.finrank (ZMod p) (pTorsSub p (VQuot G)) _ _ hmod = vRank p G := by
  haveI : Finite (VQuot G) := finite_VQuot G
  letI : Module (ZMod p) (pTorsSub p (VQuot G)) := hmod
  have h1 : Nat.card (pTorsSub p (VQuot G)) = p ^ Module.finrank (ZMod p) (pTorsSub p (VQuot G)) :=
    natCard_eq_pow_finrank p
  have h2 := natCard_vTors_eq p G
  rw [h1] at h2
  exact Nat.pow_right_injective hp.out.two_le h2

private lemma natCard_group_factor (G : Type u) [Group G] [Finite G] :
    Nat.card (gamma2 G) = Nat.card (WQuot G) * Nat.card (gamma3 G) ∧
    Nat.card G = Nat.card (VQuot G) * Nat.card (WQuot G) * Nat.card (gamma3 G) := by
  haveI : (gamma3 G).Normal := gamma3_is_normal G
  haveI : ((gamma3 G).subgroupOf (gamma2 G)).Normal := Subgroup.normal_subgroupOf
  let mkW : gamma2 G →* WQuot G := QuotientGroup.mk' ((gamma3 G).subgroupOf (gamma2 G))
  have hA : Nat.card (gamma2 G) = Nat.card (WQuot G) * Nat.card (gamma3 G) := by
    have h := natCard_domain_eq_range_mul_ker mkW (QuotientGroup.mk'_surjective _)
    have hk : Nat.card mkW.ker = Nat.card (gamma3 G) := by
      change Nat.card (QuotientGroup.mk' ((gamma3 G).subgroupOf (gamma2 G))).ker = Nat.card (gamma3 G)
      rw [QuotientGroup.ker_mk']
      apply Nat.card_congr
      refine
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun d => ⟨⟨d.1, gamma3_le_gamma2 G d.2⟩, d.2⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
    rwa [hk] at h
  have hG : Nat.card G = Nat.card (VQuot G) * Nat.card (gamma2 G) := by
    have hsurj : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
      fun x => Quotient.inductionOn' x fun g => ⟨g, rfl⟩
    have h := natCard_domain_eq_range_mul_ker (Abelianization.of : G →* Abelianization G) hsurj
    have hk : Nat.card (Abelianization.of : G →* Abelianization G).ker = Nat.card (gamma2 G) := by
      rw [gamma2_eq_commutator, Abelianization.ker_of]
    have cV : Nat.card (Abelianization G) = Nat.card (VQuot G) :=
      Nat.card_congr Additive.ofMul
    rwa [hk, cV] at h
  exact ⟨hA, by rw [hG, hA, mul_assoc]⟩

private lemma vRank_ge_two_of_dRank_pos (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hclass : gamma4 G = ⊥) (hr : 1 ≤ dRank p G hclass) : 2 ≤ vRank p G := by
  by_contra hlt
  have hle : vRank p G ≤ 1 := by omega
  have hw := finrank_W1_le_choose_two p (G := G)
  have hch : (vRank p G).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hch] at hw
  have hw0 : Module.finrank (ZMod p) (W1 p G) = 0 := Nat.le_zero.mp hw
  haveI : Finite (WQuot G) := finite_WQuot G
  haveI : Finite (W1 p G) := finite_W1 p G
  have hWcard : Nat.card (W1 p G) = 1 := by
    rw [natCard_eq_pow_finrank p, hw0, pow_zero]
  haveI : Subsingleton (W1 p G) := (Nat.card_eq_one_iff_unique.mp hWcard).1
  have hspan := gamma1Map_spanning p hclass
  have hbot : (⨆ v : V1 p G, LinearMap.range (gamma1Map p G hclass v)) = ⊥ := by
    rw [iSup_eq_bot]; intro v
    rw [LinearMap.range_eq_bot]; ext w
    rw [Subsingleton.elim w 0, map_zero, LinearMap.zero_apply]
  unfold HasSpanningImage at hspan
  rw [hbot] at hspan
  haveI : Subsingleton (D1 p G hclass) := by
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ (⊥ : Submodule (ZMod p) (D1 p G hclass)) := by rw [hspan]; exact Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule (ZMod p) (D1 p G hclass)) := by rw [hspan]; exact Submodule.mem_top
    rw [(Submodule.mem_bot (ZMod p)).mp hx, (Submodule.mem_bot (ZMod p)).mp hy]
  have hd0 : dRank p G hclass = 0 := Module.finrank_zero_of_subsingleton
  omega

private lemma isPGroup_VQuot {p : ℕ} {G : Type u} [Group G] (hpG : IsPGroup p G) :
    ∀ v : VQuot G, ∃ k : ℕ, (p ^ k) • v = 0 := by
  intro v
  rcases QuotientGroup.mk_surjective (Additive.toMul v) with ⟨g, hg⟩
  have hv : v = Additive.ofMul (Abelianization.of g) := Additive.toMul.injective hg.symm
  subst hv
  obtain ⟨k, hk⟩ := hpG g
  refine ⟨k, ?_⟩
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_ofMul, toMul_zero, ← map_pow, hk, map_one]

private lemma isPGroup_WQuot {p : ℕ} {G : Type u} [Group G] (hpG : IsPGroup p G) :
    IsPGroup p (WQuot G) := by
  haveI : (gamma3 G).Normal := gamma3_is_normal G
  haveI : ((gamma3 G).subgroupOf (gamma2 G)).Normal := Subgroup.normal_subgroupOf
  intro q
  rcases QuotientGroup.mk'_surjective ((gamma3 G).subgroupOf (gamma2 G)) q with ⟨a, rfl⟩
  obtain ⟨k, hk⟩ := hpG a.1
  refine ⟨k, ?_⟩
  have ha : a ^ p ^ k = 1 := Subtype.ext (by simp [hk])
  change QuotientGroup.mk' ((gamma3 G).subgroupOf (gamma2 G)) a ^ p ^ k = 1
  rw [← map_pow, ha, map_one]

private lemma isPGroup_WQuot_add {p : ℕ} {G : Type u} [Group G] (hpG : IsPGroup p G) :
    ∀ w : Additive (WQuot G), ∃ k : ℕ, (p ^ k) • w = 0 := by
  intro w
  obtain ⟨k, hk⟩ := isPGroup_WQuot hpG (Additive.toMul w)
  exact ⟨k, Additive.toMul.injective (by simpa using hk)⟩

private lemma isPGroup_quotAdd {p : ℕ} {M : Type*} [AddCommGroup M]
    (hpM : ∀ x : M, ∃ k : ℕ, (p ^ k) • x = 0) (U : AddSubgroup M) :
    IsPGroup p (Multiplicative (M ⧸ U)) := by
  intro q
  rcases QuotientAddGroup.mk'_surjective U (Multiplicative.toAdd q) with ⟨x, hx⟩
  have hq : q = Multiplicative.ofAdd (QuotientAddGroup.mk' U x) := Multiplicative.toAdd.injective hx.symm
  subst hq
  obtain ⟨k, hk⟩ := hpM x
  refine ⟨k, ?_⟩
  apply Multiplicative.toAdd.injective
  change (p ^ k) • (QuotientAddGroup.mk' U x) = 0
  rw [← map_nsmul, hk, map_zero]

private lemma natCard_eq_pow_of_isPGroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hpG : IsPGroup p G) : ∃ a : ℕ, Nat.card G = p ^ a :=
  IsPGroup.iff_card.mp hpG

/-! ### All-Integer Hall Collection in Class-≤2 Groups -/

private lemma hall_comm_mul_left {Q : Type*} [Group Q]
    (hc : ∀ a b c : Q, comm a b * c = c * comm a b) (x y z : Q) :
    comm (x * y) z = comm x z * comm y z := by
  rw [comm_mul_left_exact, (hc x z y⁻¹).symm]; group

private lemma hall_comm_mul_right {Q : Type*} [Group Q]
    (hc : ∀ a b c : Q, comm a b * c = c * comm a b) (x y z : Q) :
    comm x (y * z) = comm x y * comm x z := by
  rw [comm_mul_right_exact, (hc x y z⁻¹).symm]
  have h1 : comm x y * z⁻¹ * z = comm x y := by group
  rw [h1, (hc x y (comm x z)).symm]

private lemma hall_comm_zpow_left {Q : Type*} [Group Q]
    (hc : ∀ a b c : Q, comm a b * c = c * comm a b) (x y : Q) (m : ℤ) :
    comm (x ^ m) y = comm x y ^ m := by
  let φ : Multiplicative ℤ →* Q :=
    { toFun := fun k => comm (x ^ Multiplicative.toAdd k) y
      map_one' := by simp [comm_one_left]
      map_mul' := fun a b => by
        change comm (x ^ (Multiplicative.toAdd a + Multiplicative.toAdd b)) y = _
        rw [zpow_add, hall_comm_mul_left hc] }
  have h := map_zpow φ (Multiplicative.ofAdd 1) m
  simpa [φ] using h

private lemma hall_comm_zpow_right {Q : Type*} [Group Q]
    (hc : ∀ a b c : Q, comm a b * c = c * comm a b) (x y : Q) (m : ℤ) :
    comm x (y ^ m) = comm x y ^ m := by
  rw [comm_swap, hall_comm_zpow_left hc, comm_swap, inv_zpow, inv_inv]

private lemma hall_collect_nat {Q : Type*} [Group Q]
    (hc : ∀ a b c : Q, comm a b * c = c * comm a b) (x y : Q) (m : ℕ) :
    (x * y) ^ m = x ^ m * y ^ m * comm y x ^ (((m : ℤ) * ((m : ℤ) - 1)) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hswap : y ^ m * x = x * y ^ m * comm y x ^ (m : ℤ) := by
      have h1 : comm (y ^ (m : ℤ)) x = comm y x ^ (m : ℤ) := hall_comm_zpow_left hc y x m
      rw [zpow_natCast] at h1
      rw [← h1]; simp only [comm]; group
    have hcent : ∀ k : ℤ, ∀ g : Q, comm y x ^ k * g = g * comm y x ^ k :=
      fun k g => (Commute.zpow_left (hc y x g) k)
    have hexp : (m : ℤ) * ((m : ℤ) - 1) / 2 + (m : ℤ) =
        ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) / 2 := by
      have h1 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) =
          (m : ℤ) * ((m : ℤ) - 1) + 2 * (m : ℤ) := by
        push_cast; ring
      rw [h1]; omega
    calc (x * y) ^ (m + 1)
        = (x * y) ^ m * (x * y) := pow_succ _ _
      _ = x ^ m * y ^ m * comm y x ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) * (x * y) := by rw [ih]
      _ = x ^ m * (y ^ m * x) * y * comm y x ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) := by
          rw [mul_assoc (x ^ m * y ^ m), hcent _ (x * y)]; group
      _ = x ^ m * (x * y ^ m * comm y x ^ (m : ℤ)) * y *
            comm y x ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) := by rw [hswap]
      _ = x ^ m * x * (y ^ m * y) *
            (comm y x ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) * comm y x ^ (m : ℤ)) := by
          have h1 : x ^ m * (x * y ^ m * comm y x ^ (m : ℤ)) * y =
              x ^ m * (x * y ^ m) * (comm y x ^ (m : ℤ) * y) := by group
          rw [h1, hcent (m : ℤ) y]
          have h2 : x ^ m * (x * y ^ m) * (y * comm y x ^ (m : ℤ)) *
              comm y x ^ ((m : ℤ) * ((m : ℤ) - 1) / 2) =
              x ^ m * x * (y ^ m * y) *
                (comm y x ^ (m : ℤ) * comm y x ^ ((m : ℤ) * ((m : ℤ) - 1) / 2)) := by group
          rw [h2, hcent (m : ℤ)]
      _ = x ^ (m + 1) * y ^ (m + 1) *
            comm y x ^ (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) / 2) := by
          rw [← pow_succ, ← pow_succ, ← zpow_add, hexp]

/-- All-integer Hall collection in a group whose commutators are central (class `≤ 2`). -/
private lemma hall_collect_class2 {Q : Type*} [Group Q]
    (hc : ∀ a b c : Q, comm a b * c = c * comm a b) (x y : Q) (n : ℤ) :
    (x * y) ^ n = x ^ n * y ^ n * comm y x ^ (n * (n - 1) / 2) := by
  have hcent : ∀ k : ℤ, ∀ g : Q, comm y x ^ k * g = g * comm y x ^ k :=
    fun k g => Commute.zpow_left (hc y x g) k
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa only [zpow_natCast] using hall_collect_nat hc x y m
  · have hpos := hall_collect_nat hc x y m
    have hswap : y ^ (-(m : ℤ)) * x ^ (-(m : ℤ)) =
        x ^ (-(m : ℤ)) * y ^ (-(m : ℤ)) * comm y x ^ ((m : ℤ) * (m : ℤ)) := by
      have h1 : comm (y ^ (-(m : ℤ))) (x ^ (-(m : ℤ))) = comm y x ^ ((m : ℤ) * (m : ℤ)) := by
        rw [hall_comm_zpow_left hc, hall_comm_zpow_right hc, ← zpow_mul]
        congr 1; ring
      rw [← h1]; simp only [comm]; group
    have hexp : (m : ℤ) * (m : ℤ) + -((m : ℤ) * ((m : ℤ) - 1) / 2) =
        -(m : ℤ) * (-(m : ℤ) - 1) / 2 := by
      have hev : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) - 1) := by
        rcases Int.even_or_odd (m : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * ((m : ℤ) - 1), by rw [ht]; ring⟩
        · exact ⟨(m : ℤ) * t, by rw [ht]; ring⟩
      rcases hev with ⟨k, hk⟩
      have hk2 : -(m : ℤ) * (-(m : ℤ) - 1) = 2 * ((m : ℤ) * (m : ℤ) - k) := by
        have h : -(m : ℤ) * (-(m : ℤ) - 1) =
            2 * ((m : ℤ) * (m : ℤ)) - (m : ℤ) * ((m : ℤ) - 1) := by ring
        rw [h, hk]; ring
      rw [hk, hk2]; omega
    calc (x * y) ^ (-(m : ℤ))
        = ((x * y) ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast]
      _ = comm y x ^ (-((m : ℤ) * ((m : ℤ) - 1) / 2)) * (y ^ (-(m : ℤ)) * x ^ (-(m : ℤ))) := by
          rw [hpos, mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_natCast y, ← zpow_natCast x,
            ← zpow_neg, ← zpow_neg]
      _ = (y ^ (-(m : ℤ)) * x ^ (-(m : ℤ))) * comm y x ^ (-((m : ℤ) * ((m : ℤ) - 1) / 2)) := by
          rw [hcent]
      _ = x ^ (-(m : ℤ)) * y ^ (-(m : ℤ)) *
            (comm y x ^ ((m : ℤ) * (m : ℤ)) * comm y x ^ (-((m : ℤ) * ((m : ℤ) - 1) / 2))) := by
          rw [hswap, mul_assoc]
      _ = x ^ (-(m : ℤ)) * y ^ (-(m : ℤ)) * comm y x ^ (-(m : ℤ) * (-(m : ℤ) - 1) / 2) := by
          rw [← zpow_add, hexp]

/-! ### Canonical Projections and Alternating Bracket `β : V × V → W` -/

private def toV {G : Type u} [Group G] (g : G) : VQuot G :=
  Additive.ofMul (Abelianization.of g)

private lemma toV_one {G : Type u} [Group G] : toV (1 : G) = 0 := rfl

private lemma toV_mul {G : Type u} [Group G] (x y : G) : toV (x * y) = toV x + toV y := by
  simp [toV]

private lemma toV_zpow {G : Type u} [Group G] (x : G) (n : ℤ) : toV (x ^ n) = n • toV x := by
  simp [toV]

private lemma toV_nsmul {G : Type u} [Group G] (x : G) (n : ℕ) : toV (x ^ n) = n • toV x := by
  simp [toV]

private lemma toV_eq_zero_iff {G : Type u} [Group G] (g : G) : toV g = 0 ↔ g ∈ gamma2 G := by
  rw [gamma2_eq_commutator]
  change Additive.ofMul (Abelianization.of g) = 0 ↔ g ∈ _root_.commutator G
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  exact ⟨fun h => Additive.ofMul.injective h, fun h => congrArg Additive.ofMul h⟩

private lemma toV_surj {G : Type u} [Group G] : Function.Surjective (toV (G := G)) := fun v => by
  rcases QuotientGroup.mk_surjective (Additive.toMul v) with ⟨g, hg⟩
  exact ⟨g, Additive.toMul.injective hg⟩

private def toW {G : Type u} [Group G] (a : gamma2 G) : Additive (WQuot G) :=
  Additive.ofMul (QuotientGroup.mk a : WQuot G)

private lemma toW_one {G : Type u} [Group G] : toW (1 : gamma2 G) = 0 := rfl

private lemma toW_mul {G : Type u} [Group G] (a b : gamma2 G) :
    toW (a * b) = toW a + toW b := by
  haveI : (gamma3 G).Normal := gamma3_is_normal G
  haveI : ((gamma3 G).subgroupOf (gamma2 G)).Normal := Subgroup.normal_subgroupOf
  change Additive.ofMul (QuotientGroup.mk (a * b) : WQuot G) =
    Additive.ofMul ((QuotientGroup.mk a : WQuot G) * (QuotientGroup.mk b : WQuot G))
  rfl

private lemma toW_hom {G : Type u} [Group G] :
    ∃ φ : gamma2 G →* Multiplicative (Additive (WQuot G)), ∀ a, φ a = Multiplicative.ofAdd (toW a) :=
  ⟨{ toFun := fun a => Multiplicative.ofAdd (toW a)
     map_one' := rfl
     map_mul' := fun a b => by simp [toW_mul] }, fun _ => rfl⟩

private lemma toW_zpow {G : Type u} [Group G] (a : gamma2 G) (n : ℤ) :
    toW (a ^ n) = n • toW a := by
  obtain ⟨φ, hφ⟩ := toW_hom (G := G)
  have h := map_zpow φ a n
  rw [hφ, hφ] at h
  exact Multiplicative.ofAdd.injective h

private lemma toW_nsmul {G : Type u} [Group G] (a : gamma2 G) (n : ℕ) :
    toW (a ^ n) = n • toW a := by
  obtain ⟨φ, hφ⟩ := toW_hom (G := G)
  have h := map_pow φ a n
  rw [hφ, hφ] at h
  exact Multiplicative.ofAdd.injective h

private lemma toW_eq_zero_iff {G : Type u} [Group G] (a : gamma2 G) :
    toW a = 0 ↔ a.1 ∈ gamma3 G := by
  haveI : (gamma3 G).Normal := gamma3_is_normal G
  haveI : ((gamma3 G).subgroupOf (gamma2 G)).Normal := Subgroup.normal_subgroupOf
  change Additive.ofMul (QuotientGroup.mk a : WQuot G) = 0 ↔ a.1 ∈ gamma3 G
  constructor
  · intro h
    have h1 : (QuotientGroup.mk a : WQuot G) = 1 := Additive.ofMul.injective h
    exact (QuotientGroup.eq_one_iff a).mp h1
  · intro h
    have h1 : (QuotientGroup.mk a : WQuot G) = 1 := (QuotientGroup.eq_one_iff a).mpr h
    exact congrArg Additive.ofMul h1

private lemma toW_eq_iff {G : Type u} [Group G] (a b : gamma2 G) :
    toW a = toW b ↔ a.1 * b.1⁻¹ ∈ gamma3 G := by
  haveI : (gamma3 G).Normal := gamma3_is_normal G
  haveI : ((gamma3 G).subgroupOf (gamma2 G)).Normal := Subgroup.normal_subgroupOf
  constructor
  · intro h
    have h1 : (QuotientGroup.mk a : gamma2 G ⧸ (gamma3 G).subgroupOf (gamma2 G)) =
        QuotientGroup.mk b := Additive.ofMul.injective h
    have h2 : a⁻¹ * b ∈ (gamma3 G).subgroupOf (gamma2 G) := QuotientGroup.eq.mp h1
    change a.1⁻¹ * b.1 ∈ gamma3 G at h2
    have h3 : (gamma3 G).Normal := gamma3_is_normal G
    have h4 : b.1⁻¹ * a.1 ∈ gamma3 G := by
      have := (gamma3 G).inv_mem h2
      simpa using this
    simpa [mul_assoc] using h3.conj_mem _ h4 a.1
  · intro h
    have h1 : b.1⁻¹ * a.1 ∈ gamma3 G := by
      have h3 : (gamma3 G).Normal := gamma3_is_normal G
      simpa [mul_assoc] using h3.conj_mem _ h a.1⁻¹
    have h2 : a⁻¹ * b ∈ (gamma3 G).subgroupOf (gamma2 G) := by
      change a.1⁻¹ * b.1 ∈ gamma3 G
      have := (gamma3 G).inv_mem h1; simpa using this
    have hq : (QuotientGroup.mk a : WQuot G) = QuotientGroup.mk b := QuotientGroup.eq.mpr h2
    exact congrArg Additive.ofMul hq

private lemma toW_surj {G : Type u} [Group G] : Function.Surjective (toW (G := G)) := fun w => by
  rcases QuotientGroup.mk_surjective (Additive.toMul w) with ⟨a, ha⟩
  exact ⟨a, Additive.toMul.injective ha⟩

private lemma toW_list_prod {G : Type u} [Group G] (L : List (gamma2 G)) :
    toW L.prod = (L.map toW).sum := by
  induction L with
  | nil => simp [toW_one]
  | cons a L ih => simp [toW_mul, ih]

private def commW {G : Type u} [Group G] (x y : G) : Additive (WQuot G) :=
  toW ⟨comm x y, comm_mem_g2 x y⟩

private lemma commW_self {G : Type u} [Group G] (x : G) : commW x x = 0 := by
  rw [commW, toW_eq_zero_iff]; simp [comm_self_eq_one, (gamma3 G).one_mem]

private lemma commW_one_left {G : Type u} [Group G] (x : G) : commW 1 x = 0 := by
  rw [commW, toW_eq_zero_iff]; simp [comm_one_left, (gamma3 G).one_mem]

private lemma commW_one_right {G : Type u} [Group G] (x : G) : commW x 1 = 0 := by
  rw [commW, toW_eq_zero_iff]; simp [comm_one_right, (gamma3 G).one_mem]

private lemma commW_eq_zero_of_mem_g2_left {G : Type u} [Group G] {a : G} (ha : a ∈ gamma2 G)
    (g : G) : commW a g = 0 :=
  (toW_eq_zero_iff _).mpr (comm_mem_g3 ha g)

private lemma commW_eq_zero_of_mem_g2_right {G : Type u} [Group G] (g : G) {a : G}
    (ha : a ∈ gamma2 G) : commW g a = 0 :=
  (toW_eq_zero_iff _).mpr (comm_mem_g3_right g ha)

private lemma commW_mul_left {G : Type u} [Group G] (x y z : G) :
    commW (x * y) z = commW x z + commW y z := by
  rw [commW, commW, commW, ← toW_mul, toW_eq_iff]
  change comm (x * y) z * (comm x z * comm y z)⁻¹ ∈ gamma3 G
  rw [comm_mul_left_exact]
  have heq : y⁻¹ * comm x z * y * comm y z * (comm x z * comm y z)⁻¹ = comm y (comm x z)⁻¹ := by
    simp only [comm]; group
  rw [heq]
  exact comm_mem_g3_right y ((gamma2 G).inv_mem (comm_mem_g2 x z))

private lemma commW_mul_right {G : Type u} [Group G] (x y z : G) :
    commW x (y * z) = commW x y + commW x z := by
  rw [commW, commW, commW, ← toW_mul, toW_eq_iff]
  change comm x (y * z) * (comm x y * comm x z)⁻¹ ∈ gamma3 G
  rw [comm_mul_right_exact]
  have h1 : comm x z * (z⁻¹ * comm x y * z) * (comm x y * comm x z)⁻¹ =
      (comm x z * comm z (comm x y)⁻¹ * (comm x z)⁻¹) *
        (comm x z * comm x y * (comm x z)⁻¹ * (comm x y)⁻¹) := by
    simp only [comm]; group
  rw [h1]
  haveI : (gamma3 G).Normal := gamma3_is_normal G
  refine (gamma3 G).mul_mem ?_ ?_
  · exact Subgroup.Normal.conj_mem inferInstance _
      (comm_mem_g3_right z ((gamma2 G).inv_mem (comm_mem_g2 x y))) (comm x z)
  · have h2 : comm x z * comm x y * (comm x z)⁻¹ * (comm x y)⁻¹ =
        comm (comm x z)⁻¹ (comm x y)⁻¹ := by simp only [comm]; group
    rw [h2]
    exact comm_mem_g3 ((gamma2 G).inv_mem (comm_mem_g2 x z)) _

private def betaW (G : Type u) [Group G] :
    VQuot G →+ (VQuot G →+ Additive (WQuot G)) :=
  let rightHom (x : G) : VQuot G →+ Additive (WQuot G) :=
    let gHom : G →* Multiplicative (Additive (WQuot G)) :=
      { toFun := fun y => Multiplicative.ofAdd (commW x y)
        map_one' := by simp [commW_one_right]
        map_mul' := fun y z => by simp [commW_mul_right] }
    { toFun := fun v => Multiplicative.toAdd (Abelianization.lift gHom (Additive.toMul v))
      map_zero' := by simp
      map_add' := fun a b => by simp }
  let leftHom : G →* Multiplicative (VQuot G →+ Additive (WQuot G)) :=
    { toFun := fun x => Multiplicative.ofAdd (rightHom x)
      map_one' := by
        apply Multiplicative.toAdd.injective; apply AddMonoidHom.ext; intro v
        obtain ⟨y, rfl⟩ := toV_surj (G := G) v
        simp [rightHom, toV, commW_one_left]
      map_mul' := fun x₁ x₂ => by
        apply Multiplicative.toAdd.injective; apply AddMonoidHom.ext; intro v
        obtain ⟨y, rfl⟩ := toV_surj (G := G) v
        simp [rightHom, toV, commW_mul_left] }
  { toFun := fun u => Multiplicative.toAdd (Abelianization.lift leftHom (Additive.toMul u))
    map_zero' := by simp
    map_add' := fun a b => by simp }

private lemma betaW_apply {G : Type u} [Group G] (x y : G) :
    betaW G (toV x) (toV y) = commW x y := by
  simp [betaW, toV]

private lemma toW_mul_zpow_class2 {G : Type u} [Group G] (x y : G) (n : ℤ)
    (hx : x ^ n ∈ gamma2 G) (hy : y ^ n ∈ gamma2 G) (hxy : (x * y) ^ n ∈ gamma2 G) :
    toW ⟨(x * y) ^ n, hxy⟩ = toW ⟨x ^ n, hx⟩ + toW ⟨y ^ n, hy⟩ +
      (n * (n - 1) / 2) • commW y x := by
  haveI : (gamma3 G).Normal := gamma3_is_normal G
  let Q := G ⧸ gamma3 G
  let mkQ : G →* Q := QuotientGroup.mk' (gamma3 G)
  have hc : ∀ a b c : Q, comm a b * c = c * comm a b := by
    intro a b c
    refine Quotient.inductionOn₃' a b c fun g₁ g₂ g₃ => ?_
    change QuotientGroup.mk (comm g₁ g₂ * g₃) = QuotientGroup.mk (g₃ * comm g₁ g₂)
    rw [QuotientGroup.eq]
    have h : (comm g₁ g₂ * g₃)⁻¹ * (g₃ * comm g₁ g₂) = comm g₃ (comm g₁ g₂) := by
      simp only [comm]; group
    rw [h]
    exact comm_mem_g3_right g₃ (comm_mem_g2 g₁ g₂)
  have hcol := hall_collect_class2 hc (mkQ x) (mkQ y) n
  rw [← map_mul, ← map_zpow, ← map_zpow, ← map_zpow, ← map_comm, ← map_zpow,
    ← map_mul, ← map_mul] at hcol
  have hmem : ((x * y) ^ n)⁻¹ * (x ^ n * y ^ n * comm y x ^ (n * (n - 1) / 2)) ∈ gamma3 G :=
    QuotientGroup.eq.mp hcol
  have hmem' : (x * y) ^ n * (x ^ n * y ^ n * comm y x ^ (n * (n - 1) / 2))⁻¹ ∈ gamma3 G := by
    have hinv := (gamma3 G).inv_mem hmem
    have hconj := Subgroup.Normal.conj_mem inferInstance _ hinv ((x * y) ^ n)
    simpa [mul_assoc] using hconj
  let rhs : gamma2 G :=
    ⟨x ^ n, hx⟩ * ⟨y ^ n, hy⟩ * ⟨comm y x, comm_mem_g2 y x⟩ ^ (n * (n - 1) / 2)
  have heqW : toW ⟨(x * y) ^ n, hxy⟩ = toW rhs :=
    (toW_eq_iff _ _).mpr hmem'
  rw [heqW, toW_mul, toW_mul, toW_zpow]; rfl

private lemma toW_mul_g2_zpow {G : Type u} [Group G] (x : G) {a : G} (ha : a ∈ gamma2 G)
    (n : ℤ) (hx : x ^ n ∈ gamma2 G) (hxa : (x * a) ^ n ∈ gamma2 G) :
    toW ⟨(x * a) ^ n, hxa⟩ = toW ⟨x ^ n, hx⟩ + n • toW ⟨a, ha⟩ := by
  have ha_pow : a ^ n ∈ gamma2 G := (gamma2 G).zpow_mem ha n
  rw [toW_mul_zpow_class2 x a n hx ha_pow hxa, commW_eq_zero_of_mem_g2_left ha x, smul_zero,
    add_zero, show (⟨a ^ n, ha_pow⟩ : gamma2 G) = ⟨a, ha⟩ ^ n from Subtype.ext (by simp),
    toW_zpow]

private lemma toW_eval_shift {G : Type u} [Group G] (hclass : gamma4 G = ⊥)
    {k : ℕ} (w : FreeGroup (Fin k)) (N : Normalization w)
    (x₀ : G) (a₀ : gamma2 G) (u v : Fin N.q → G) (z : Fin N.nu → G)
    (hxn : x₀ ^ N.n ∈ gamma2 G) (hxan : (x₀ * a₀.1) ^ N.n ∈ gamma2 G)
    (htail : G) (ht : htail ∈ gamma3 G) :
    let val := (x₀ * a₀.1) ^ N.n *
      (List.ofFn fun i : Fin N.q => comm (x₀ * a₀.1) (u i) ^ N.b i).prod *
      (List.ofFn fun j : Fin N.nu => comm (x₀ * a₀.1) (z j) ^ N.c j).prod *
      (List.ofFn fun i : Fin N.q => comm (u i) (v i) ^ N.e i).prod * htail
    ∃ hv : val ∈ gamma2 G,
      toW ⟨val, hv⟩ =
        toW ⟨x₀ ^ N.n, hxn⟩ +
        (∑ i : Fin N.q, N.b i • commW x₀ (u i)) +
        (∑ j : Fin N.nu, N.c j • commW x₀ (z j)) +
        N.n • toW a₀ +
        (∑ i : Fin N.q, N.e i • commW (u i) (v i)) := by
  let _ := hclass
  intro val
  let Lb : List (gamma2 G) := List.ofFn fun i : Fin N.q =>
    ⟨comm (x₀ * a₀.1) (u i), comm_mem_g2 _ _⟩ ^ N.b i
  let Lc : List (gamma2 G) := List.ofFn fun j : Fin N.nu =>
    ⟨comm (x₀ * a₀.1) (z j), comm_mem_g2 _ _⟩ ^ N.c j
  let Le : List (gamma2 G) := List.ofFn fun i : Fin N.q =>
    ⟨comm (u i) (v i), comm_mem_g2 _ _⟩ ^ N.e i
  let elem : gamma2 G :=
    ⟨(x₀ * a₀.1) ^ N.n, hxan⟩ * Lb.prod * Lc.prod * Le.prod * ⟨htail, gamma3_le_gamma2 G ht⟩
  have hval : elem.1 = val := by
    simp only [elem, Lb, Lc, Le, val, Subgroup.coe_mul, subgroup_coe_list_prod,
      List.map_ofFn, Function.comp_def, Subgroup.coe_zpow]
  refine ⟨hval ▸ elem.2, ?_⟩
  have heq : (⟨val, hval ▸ elem.2⟩ : gamma2 G) = elem := Subtype.ext hval.symm
  rw [heq, toW_mul, toW_mul, toW_mul, toW_mul, (toW_eq_zero_iff ⟨htail, gamma3_le_gamma2 G ht⟩).mpr ht,
    add_zero, toW_mul_g2_zpow x₀ a₀.2 N.n hxn hxan]
  have hsum_ofFn : ∀ {m : ℕ} (f : Fin m → gamma2 G) (g : Fin m → Additive (WQuot G)),
      (∀ i, toW (f i) = g i) → toW (List.ofFn f).prod = ∑ i : Fin m, g i := by
    intro m f g hfg
    rw [toW_list_prod, List.map_ofFn, Fin.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => hfg i
  have hLb : toW Lb.prod = ∑ i : Fin N.q, N.b i • commW x₀ (u i) := by
    refine hsum_ofFn _ _ fun i => ?_
    rw [toW_zpow]; change N.b i • commW (x₀ * a₀.1) (u i) = _
    rw [commW_mul_left, commW_eq_zero_of_mem_g2_left a₀.2, add_zero]
  have hLc : toW Lc.prod = ∑ j : Fin N.nu, N.c j • commW x₀ (z j) := by
    refine hsum_ofFn _ _ fun j => ?_
    rw [toW_zpow]; change N.c j • commW (x₀ * a₀.1) (z j) = _
    rw [commW_mul_left, commW_eq_zero_of_mem_g2_left a₀.2, add_zero]
  have hLe : toW Le.prod = ∑ i : Fin N.q, N.e i • commW (u i) (v i) := by
    refine hsum_ofFn _ _ fun i => ?_
    rw [toW_zpow]; rfl
  rw [hLb, hLc, hLe]; abel

/-! ### Packing/Unpacking Normalization Tuples and `evalNF` -/

private def pack {k : ℕ} {w : FreeGroup (Fin k)} (N : Normalization w) {α : Type*}
    (x : α) (u v : Fin N.q → α) (z : Fin N.nu → α) : Fin k → α :=
  fun l =>
    let idx := N.naming.symm l
    if h0 : idx.val = 0 then x
    else if h1 : idx.val < 1 + 2 * N.q then
      if idx.val % 2 = 1 then u ⟨(idx.val - 1) / 2, by omega⟩
      else v ⟨(idx.val - 2) / 2, by omega⟩
    else z ⟨idx.val - (1 + 2 * N.q), by omega⟩

private lemma pack_x {k : ℕ} {w : FreeGroup (Fin k)} (N : Normalization w) {α : Type*}
    (x : α) (u v : Fin N.q → α) (z : Fin N.nu → α) :
    pack N x u v z (N.naming ⟨0, by omega⟩) = x := by
  simp [pack]

private lemma pack_u {k : ℕ} {w : FreeGroup (Fin k)} (N : Normalization w) {α : Type*}
    (x : α) (u v : Fin N.q → α) (z : Fin N.nu → α) (i : Fin N.q) :
    pack N x u v z (N.naming ⟨1 + 2 * i.val, by omega⟩) = u i := by
  have hi := i.isLt
  simp only [pack, Equiv.symm_apply_apply]
  have h0 : ¬ (1 + 2 * i.val = 0) := by omega
  have h1 : 1 + 2 * i.val < 1 + 2 * N.q := by omega
  have h2 : (1 + 2 * i.val) % 2 = 1 := by omega
  simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte]
  congr 1; ext; dsimp; omega

private lemma pack_v {k : ℕ} {w : FreeGroup (Fin k)} (N : Normalization w) {α : Type*}
    (x : α) (u v : Fin N.q → α) (z : Fin N.nu → α) (i : Fin N.q) :
    pack N x u v z (N.naming ⟨2 + 2 * i.val, by omega⟩) = v i := by
  have hi := i.isLt
  simp only [pack, Equiv.symm_apply_apply]
  have h0 : ¬ (2 + 2 * i.val = 0) := by omega
  have h1 : 2 + 2 * i.val < 1 + 2 * N.q := by omega
  have h2 : ¬ ((2 + 2 * i.val) % 2 = 1) := by omega
  simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte]
  congr 1; ext; dsimp; omega

private lemma pack_z {k : ℕ} {w : FreeGroup (Fin k)} (N : Normalization w) {α : Type*}
    (x : α) (u v : Fin N.q → α) (z : Fin N.nu → α) (j : Fin N.nu) :
    pack N x u v z (N.naming ⟨1 + 2 * N.q + j.val, by omega⟩) = z j := by
  have hj := j.isLt
  simp only [pack, Equiv.symm_apply_apply]
  have h0 : ¬ (1 + 2 * N.q + j.val = 0) := by omega
  have h1 : ¬ (1 + 2 * N.q + j.val < 1 + 2 * N.q) := by omega
  simp only [h0, h1, ↓reduceDIte]
  congr 1; ext; dsimp; omega

private def packEquiv {k : ℕ} {w : FreeGroup (Fin k)} (N : Normalization w) (α : Type*) :
    (α × (Fin N.q → α) × (Fin N.q → α) × (Fin N.nu → α)) ≃ (Fin k → α) where
  toFun t := pack N t.1 t.2.1 t.2.2.1 t.2.2.2
  invFun f :=
    (f (N.naming ⟨0, by omega⟩),
     fun i => f (N.naming ⟨1 + 2 * i.val, by omega⟩),
     fun i => f (N.naming ⟨2 + 2 * i.val, by omega⟩),
     fun j => f (N.naming ⟨1 + 2 * N.q + j.val, by omega⟩))
  left_inv t := by
    rcases t with ⟨x, u, v, z⟩
    refine Prod.ext (pack_x N x u v z) (Prod.ext (funext fun i => pack_u N x u v z i)
      (Prod.ext (funext fun i => pack_v N x u v z i) (funext fun j => pack_z N x u v z j)))
  right_inv f := by
    funext l
    dsimp only [pack]
    split_ifs with h0 h1 h2
    · conv_rhs => rw [← N.naming.apply_symm_apply l]
      congr 2; exact Fin.ext h0.symm
    · conv_rhs => rw [← N.naming.apply_symm_apply l]
      congr 2; exact Fin.ext (by dsimp; omega)
    · conv_rhs => rw [← N.naming.apply_symm_apply l]
      congr 2; exact Fin.ext (by dsimp; omega)
    · conv_rhs => rw [← N.naming.apply_symm_apply l]
      congr 2; exact Fin.ext (by dsimp; omega)

private def evalNF {k : ℕ} {w : FreeGroup (Fin k)} (N : Normalization w) {G : Type*} [Group G]
    (x : G) (u v : Fin N.q → G) (z : Fin N.nu → G) : G :=
  x ^ N.n *
  (List.ofFn fun i : Fin N.q => comm x (u i) ^ N.b i).prod *
  (List.ofFn fun j : Fin N.nu => comm x (z j) ^ N.c j).prod *
  (List.ofFn fun i : Fin N.q => comm (u i) (v i) ^ N.e i).prod *
  evalWord N.tail (pack N x u v z)

private lemma idFibreCard_eq_evalNF {k : ℕ} {G : Type u} [Group G] [Finite G]
    (hclass : gamma4 G = ⊥) {w : FreeGroup (Fin k)} (N : Normalization w) :
    idFibreCard (G := G) w =
      Nat.card {t : G × (Fin N.q → G) × (Fin N.q → G) × (Fin N.nu → G) //
        evalNF N t.1 t.2.1 t.2.2.1 t.2.2.2 = 1} := by
  let gx := FreeGroup.of (N.naming ⟨0, by omega⟩)
  let gu := fun i : Fin N.q => FreeGroup.of (N.naming ⟨1 + 2 * i.val, by omega⟩)
  let gv := fun i : Fin N.q => FreeGroup.of (N.naming ⟨2 + 2 * i.val, by omega⟩)
  let gz := fun j : Fin N.nu => FreeGroup.of (N.naming ⟨1 + 2 * N.q + j.val, by omega⟩)
  let nf := gx ^ N.n *
    (List.ofFn fun i : Fin N.q => comm gx (gu i) ^ N.b i).prod *
    (List.ofFn fun j : Fin N.nu => comm gx (gz j) ^ N.c j).prod *
    (List.ofFn fun i : Fin N.q => comm (gu i) (gv i) ^ N.e i).prod *
    N.tail
  rw [← lemma_N0_1_aut N.phi w, lemma_N0_1_mod_gamma4 hclass N.hCong]
  unfold idFibreCard
  refine (Nat.card_congr (Equiv.subtypeEquiv (packEquiv N G) fun t => ?_)).symm
  rcases t with ⟨x, u, v, z⟩
  have hev : evalWord nf (pack N x u v z) = evalNF N x u v z := by
    simp only [evalWord, evalNF, nf, gx, gu, gv, gz, map_mul, map_zpow, map_list_prod,
      List.map_ofFn, Function.comp_def, map_comm, FreeGroup.lift_apply_of,
      pack_x, pack_u, pack_v, pack_z]
  exact ⟨fun h => hev.symm ▸ h, fun h => hev ▸ h⟩

/-! ### Case `¬ (p : ℤ) ∣ N.n`: Bijection on `A = γ₂(G)` -/

private lemma idFibre_ge_of_not_dvd (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hclass : gamma4 G = ⊥) {k : ℕ} {w : FreeGroup (Fin k)}
    (N : Normalization w) (hnd : ¬ (p : ℤ) ∣ N.n) :
    Nat.card G ^ (k - 1) ≤ idFibreCard (G := G) w := by
  rw [idFibreCard_eq_evalNF hclass N]
  have hcomm : ∀ a b : gamma2 G, a * b = b * a := fun a b =>
    Subtype.ext (class3_gamma2_comm hclass a.2 b.2)
  have hmul_zpow : ∀ (a b : gamma2 G) (n : ℤ), (a * b) ^ n = a ^ n * b ^ n := fun a b n =>
    Commute.mul_zpow (hcomm a b) n
  have hpA : IsPGroup p (gamma2 G) := hpG.to_subgroup (gamma2 G)
  have hprod_mul : ∀ {m : ℕ} (f g : Fin m → gamma2 G),
      (List.ofFn fun i => f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod := by
    intro m f g
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.ofFn_succ, List.prod_cons, ih]
      rw [mul_assoc (f 0), ← mul_assoc (g 0), hcomm (g 0), mul_assoc, mul_assoc]
  have hex_x : ∀ (u v : Fin N.q → G) (z : Fin N.nu → G),
      ∃ x : G, evalNF N x u v z = 1 := by
    intro u v z
    let ψ : gamma2 G →* gamma2 G :=
      { toFun := fun a =>
          a ^ N.n *
          (List.ofFn fun i : Fin N.q => ⟨comm a.1 (u i), comm_mem_g2 _ _⟩ ^ N.b i).prod *
          (List.ofFn fun j : Fin N.nu => ⟨comm a.1 (z j), comm_mem_g2 _ _⟩ ^ N.c j).prod
        map_one' := by
          have h1 : ∀ {m : ℕ},
              (List.ofFn fun _ : Fin m => (1 : gamma2 G)).prod = 1 :=
            List.prod_eq_one fun y hy => by
              rw [List.mem_ofFn] at hy; rcases hy with ⟨_, rfl⟩; rfl
          have h1' : ∀ (g : G), (⟨comm (1 : G) g, comm_mem_g2 _ _⟩ : gamma2 G) = 1 :=
            fun g => Subtype.ext (comm_one_left g)
          simp only [OneMemClass.coe_one, h1', one_zpow, h1, mul_one]
        map_mul' := fun a b => by
          have hb : ∀ i : Fin N.q,
              (⟨comm (a * b).1 (u i), comm_mem_g2 _ _⟩ : gamma2 G) ^ N.b i =
              (⟨comm a.1 (u i), comm_mem_g2 _ _⟩ : gamma2 G) ^ N.b i *
              (⟨comm b.1 (u i), comm_mem_g2 _ _⟩ : gamma2 G) ^ N.b i := by
            intro i; rw [← hmul_zpow]; congr 1
            exact Subtype.ext (class3_comm_mul_left hclass a.2 (u i))
          have hc : ∀ j : Fin N.nu,
              (⟨comm (a * b).1 (z j), comm_mem_g2 _ _⟩ : gamma2 G) ^ N.c j =
              (⟨comm a.1 (z j), comm_mem_g2 _ _⟩ : gamma2 G) ^ N.c j *
              (⟨comm b.1 (z j), comm_mem_g2 _ _⟩ : gamma2 G) ^ N.c j := by
            intro j; rw [← hmul_zpow]; congr 1
            exact Subtype.ext (class3_comm_mul_left hclass a.2 (z j))
          rw [hmul_zpow]
          simp_rw [hb, hc, hprod_mul]
          let A1 := a ^ N.n; let B1 := b ^ N.n
          let A2 := (List.ofFn fun i : Fin N.q => (⟨comm a.1 (u i), comm_mem_g2 _ _⟩ : gamma2 G) ^ N.b i).prod
          let B2 := (List.ofFn fun i : Fin N.q => (⟨comm b.1 (u i), comm_mem_g2 _ _⟩ : gamma2 G) ^ N.b i).prod
          let A3 := (List.ofFn fun j : Fin N.nu => (⟨comm a.1 (z j), comm_mem_g2 _ _⟩ : gamma2 G) ^ N.c j).prod
          let B3 := (List.ofFn fun j : Fin N.nu => (⟨comm b.1 (z j), comm_mem_g2 _ _⟩ : gamma2 G) ^ N.c j).prod
          change A1 * B1 * (A2 * B2) * (A3 * B3) = A1 * A2 * A3 * (B1 * B2 * B3)
          calc A1 * B1 * (A2 * B2) * (A3 * B3)
              = A1 * (B1 * A2) * B2 * A3 * B3 := by group
            _ = A1 * (A2 * B1) * B2 * A3 * B3 := by rw [hcomm B1 A2]
            _ = A1 * A2 * (B1 * B2 * A3) * B3 := by group
            _ = A1 * A2 * (A3 * (B1 * B2)) * B3 := by rw [hcomm (B1 * B2) A3]
            _ = A1 * A2 * A3 * (B1 * B2 * B3) := by group }
    have hinj : Function.Injective ψ := by
      refine (injective_iff_map_eq_one ψ).mpr fun a ha => ?_
      have hw0 : toW (ψ a) = 0 := by rw [ha, toW_one]
      have hList0 : ∀ {m : ℕ} (g : Fin m → G) (e : Fin m → ℤ),
          toW (List.ofFn fun i : Fin m => (⟨comm a.1 (g i), comm_mem_g2 _ _⟩ : gamma2 G) ^ e i).prod = 0 := by
        intro m g e
        rw [toW_list_prod, List.map_ofFn, Fin.sum_ofFn]
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [Function.comp_def]
        rw [toW_zpow]; change e i • commW a.1 (g i) = 0
        rw [commW_eq_zero_of_mem_g2_left a.2, smul_zero]
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toW_mul, toW_zpow, hList0, add_zero] at hw0
      have haW : toW a = 0 := by
        apply Additive.toMul.injective
        refine isPGroup_eq_one_of_zpow_eq_one (isPGroup_WQuot hpG) hnd ?_
        rw [← toMul_zsmul, hw0, toMul_zero]
      have ha3 : a.1 ∈ gamma3 G := (toW_eq_zero_iff a).mp haW
      have hList1 : ∀ {m : ℕ} (g : Fin m → G) (e : Fin m → ℤ),
          (List.ofFn fun i : Fin m => (⟨comm a.1 (g i), comm_mem_g2 _ _⟩ : gamma2 G) ^ e i).prod = 1 := by
        intro m g e
        refine List.prod_eq_one fun y hy => ?_
        rw [List.mem_ofFn] at hy; rcases hy with ⟨i, rfl⟩
        have : (⟨comm a.1 (g i), comm_mem_g2 _ _⟩ : gamma2 G) = 1 :=
          Subtype.ext (class3_comm_gamma3_left hclass ha3 (g i))
        rw [this, one_zpow]
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, hList1, mul_one] at ha
      exact isPGroup_eq_one_of_zpow_eq_one hpA hnd ha
    have hsurj : Function.Surjective ψ := Finite.surjective_of_injective hinj
    have htail_mem : evalWord N.tail (pack N 1 u v z) ∈ gamma3 G :=
      map_mem_gamma3 (FreeGroup.lift _) (triple_mem_gamma3 N.hTail)
    let C : gamma2 G :=
      (List.ofFn fun i : Fin N.q => ⟨comm (u i) (v i), comm_mem_g2 _ _⟩ ^ N.e i).prod *
      ⟨evalWord N.tail (pack N 1 u v z), gamma3_le_gamma2 G htail_mem⟩
    obtain ⟨a, ha⟩ := hsurj C⁻¹
    refine ⟨a.1, ?_⟩
    have ht_shift : evalWord N.tail (pack N a.1 u v z) = evalWord N.tail (pack N 1 u v z) := by
      have hpack : pack N a.1 u v z = fun l => pack N 1 u v z l * pack N a.1 (fun _ => 1) (fun _ => 1) (fun _ => 1) l := by
        funext l; dsimp only [pack]; split_ifs <;> simp
      rw [hpack]
      refine eval_triple_shift hclass N.hTail _ _ fun l => ?_
      dsimp only [pack]; split_ifs
      · exact a.2
      · exact (gamma2 G).one_mem
      · exact (gamma2 G).one_mem
      · exact (gamma2 G).one_mem
    have hval : evalNF N a.1 u v z = (ψ a * C).1 := by
      simp only [evalNF, ψ, C, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul,
        Subgroup.coe_zpow, subgroup_coe_list_prod, List.map_ofFn, Function.comp_def,
        ht_shift, mul_assoc]
    rw [hval, ha, inv_mul_cancel]; rfl
  classical
  let inj : ((Fin N.q → G) × (Fin N.q → G) × (Fin N.nu → G)) ↪
      {t : G × (Fin N.q → G) × (Fin N.q → G) × (Fin N.nu → G) //
        evalNF N t.1 t.2.1 t.2.2.1 t.2.2.2 = 1} :=
    { toFun := fun t => ⟨((hex_x t.1 t.2.1 t.2.2).choose, t), (hex_x t.1 t.2.1 t.2.2).choose_spec⟩
      inj' := fun t₁ t₂ h => by
        have := congrArg (fun s => s.1.2) h
        exact this }
  have hle := Nat.card_le_card_of_injective inj inj.injective
  have hc : Nat.card ((Fin N.q → G) × (Fin N.q → G) × (Fin N.nu → G)) = Nat.card G ^ (k - 1) := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Fin N.q), Nat.card_eq_fintype_card (α := Fin N.nu),
      Fintype.card_fin, Fintype.card_fin, ← mul_assoc, ← pow_add, ← pow_add]
    congr 1; have := N.hk; omega
  rwa [hc] at hle

/-! ### Power-Letter Quotient Fibre Engine (for `p ∣ N.n`) -/

private lemma zpow_mem_gamma2_of_pTors {p : ℕ} {G : Type u} [Group G] {n : ℤ}
    (hn : (p : ℤ) ∣ n) {x : G} (hx : toV x ∈ pTorsSub p (VQuot G)) : x ^ n ∈ gamma2 G := by
  rw [← toV_eq_zero_iff, toV_zpow]
  rcases hn with ⟨n', rfl⟩
  have hpx : p • toV x = 0 := AddMonoidHom.mem_ker.mp hx
  rw [mul_comm, mul_zsmul, natCast_zsmul, hpx, smul_zero]

private def w2Subgroup {G : Type u} [Group G] {q : ℕ} (n : ℤ) (e : Fin q → ℤ)
    (u : Fin q → G) : AddSubgroup (Additive (WQuot G)) :=
  let nW : AddSubgroup (Additive (WQuot G)) :=
    { carrier := {w | ∃ x : Additive (WQuot G), n • x = w}
      zero_mem' := ⟨0, smul_zero n⟩
      add_mem' := fun ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ => ⟨x₁ + x₂, by rw [smul_add, h₁, h₂]⟩
      neg_mem' := fun ⟨x, hx⟩ => ⟨-x, by rw [smul_neg, hx]⟩ }
  let bU (i : Fin q) : AddSubgroup (Additive (WQuot G)) :=
    { carrier := {w | ∃ g : G, e i • commW (u i) g = w}
      zero_mem' := ⟨1, by simp [commW_one_right]⟩
      add_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ * g₂, by rw [commW_mul_right, smul_add, h₁, h₂]⟩
      neg_mem' := fun ⟨g, hg⟩ => ⟨g⁻¹, by
        have : commW (u i) g⁻¹ = - commW (u i) g := by
          apply eq_neg_of_add_eq_zero_left
          rw [← commW_mul_right, inv_mul_cancel, commW_one_right]
        rw [this, smul_neg, hg]⟩ }
  nW ⊔ ⨆ i : Fin q, bU i

private lemma mem_w2Subgroup_iff {G : Type u} [Group G] {q : ℕ} (n : ℤ) (e : Fin q → ℤ)
    (u : Fin q → G) (y : Additive (WQuot G)) :
    y ∈ w2Subgroup n e u ↔
      ∃ (a₀ : gamma2 G) (v : Fin q → G),
        n • toW a₀ + ∑ i : Fin q, e i • commW (u i) (v i) = y := by
  let φ : gamma2 G × (Fin q → G) →* Multiplicative (Additive (WQuot G)) :=
    { toFun := fun av => Multiplicative.ofAdd (n • toW av.1 + ∑ i : Fin q, e i • commW (u i) (av.2 i))
      map_one' := by simp [toW_one, commW_one_right]
      map_mul' := fun ⟨a₁, v₁⟩ ⟨a₂, v₂⟩ => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
          toW_mul, commW_mul_right, smul_add, Finset.sum_add_distrib]
        abel }
  have hmem_range : (∃ (a₀ : gamma2 G) (v : Fin q → G), n • toW a₀ + ∑ i, e i • commW (u i) (v i) = y) ↔
      Multiplicative.ofAdd y ∈ φ.range := by
    constructor
    · rintro ⟨a₀, v, rfl⟩; exact ⟨(a₀, v), rfl⟩
    · rintro ⟨⟨a₀, v⟩, h⟩; exact ⟨a₀, v, Multiplicative.ofAdd.injective h⟩
  rw [hmem_range]
  let R : AddSubgroup (Additive (WQuot G)) :=
    { carrier := {w | Multiplicative.ofAdd w ∈ φ.range}
      zero_mem' := φ.range.one_mem
      add_mem' := fun ha hb => φ.range.mul_mem ha hb
      neg_mem' := fun ha => φ.range.inv_mem ha }
  change y ∈ w2Subgroup n e u ↔ y ∈ R
  suffices h : w2Subgroup n e u = R by rw [h]
  apply le_antisymm
  · refine sup_le ?_ (iSup_le fun i => ?_)
    · rintro _ ⟨w, rfl⟩
      obtain ⟨a₀, rfl⟩ := toW_surj w
      exact ⟨(a₀, fun _ => 1), by simp [φ, commW_one_right]⟩
    · rintro _ ⟨g, rfl⟩
      classical
      refine ⟨(1, Function.update (fun _ => 1) i g), ?_⟩
      apply Multiplicative.toAdd.injective
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toW_one, smul_zero, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Function.update_of_ne hji, commW_one_right]
      · intro ha; exact absurd (Finset.mem_univ i) ha
  · rintro w ⟨⟨a₀, v⟩, hw⟩
    have hw' : n • toW a₀ + ∑ i, e i • commW (u i) (v i) = w := Multiplicative.ofAdd.injective hw
    rw [← hw']
    refine (w2Subgroup n e u).add_mem ?_ ?_
    · exact AddSubgroup.mem_sup_left ⟨toW a₀, rfl⟩
    · refine AddSubgroup.sum_mem _ fun i _ => ?_
      exact AddSubgroup.mem_sup_right (AddSubgroup.mem_iSup_of_mem i ⟨v i, rfl⟩)

private noncomputable def w2Map (p : ℕ) {G : Type u} [Group G] {q nu : ℕ}
    (n : ℤ) (hn : (p : ℤ) ∣ n) (b : Fin q → ℤ) (c : Fin nu → ℤ) (e : Fin q → ℤ)
    (u : Fin q → G) (z : Fin nu → G)
    (X : pTorsSub p (VQuot G)) : Additive (WQuot G) ⧸ w2Subgroup n e u :=
  let x₀ := (toV_surj X.1).choose
  have hx₀ : toV x₀ = X.1 := (toV_surj X.1).choose_spec
  let U := w2Subgroup n e u
  QuotientAddGroup.mk' U
    (toW ⟨x₀ ^ n, zpow_mem_gamma2_of_pTors hn (hx₀.symm ▸ X.2)⟩ +
     (∑ i : Fin q, b i • betaW G X.1 (toV (u i))) +
     (∑ j : Fin nu, c j • betaW G X.1 (toV (z j))))

private lemma w2Map_eq_of_lift (p : ℕ) {G : Type u} [Group G] {q nu : ℕ}
    (n : ℤ) (hn : (p : ℤ) ∣ n) (b : Fin q → ℤ) (c : Fin nu → ℤ) (e : Fin q → ℤ)
    (u : Fin q → G) (z : Fin nu → G)
    (X : pTorsSub p (VQuot G)) (x : G) (hx : toV x = X.1) :
    w2Map p n hn b c e u z X =
      QuotientAddGroup.mk' (w2Subgroup n e u)
        (toW ⟨x ^ n, zpow_mem_gamma2_of_pTors hn (hx.symm ▸ X.2)⟩ +
         (∑ i : Fin q, b i • commW x (u i)) +
         (∑ j : Fin nu, c j • commW x (z j))) := by
  let x₀ := (toV_surj X.1).choose
  have hx₀ : toV x₀ = X.1 := (toV_surj X.1).choose_spec
  let U := w2Subgroup n e u
  have hdiff : x⁻¹ * x₀ ∈ gamma2 G := by
    rw [← toV_eq_zero_iff, toV_mul, hx₀,
      show toV x⁻¹ = - toV x from by
        apply eq_neg_of_add_eq_zero_left; rw [← toV_mul, inv_mul_cancel, toV_one],
      hx, neg_add_cancel]
  have hx_mem : x ^ n ∈ gamma2 G := zpow_mem_gamma2_of_pTors hn (hx.symm ▸ X.2)
  have hx₀_mem : x₀ ^ n ∈ gamma2 G := zpow_mem_gamma2_of_pTors hn (hx₀.symm ▸ X.2)
  have hx₀_eq : x₀ = x * (x⁻¹ * x₀) := by group
  have hpow := toW_mul_g2_zpow x hdiff n hx_mem (hx₀_eq ▸ hx₀_mem)
  have hp' : toW ⟨x₀ ^ n, hx₀_mem⟩ = toW ⟨x ^ n, hx_mem⟩ + n • toW ⟨x⁻¹ * x₀, hdiff⟩ := by
    have hxeq : (⟨x₀ ^ n, hx₀_mem⟩ : gamma2 G) =
        ⟨(x * (x⁻¹ * x₀)) ^ n, hx₀_eq ▸ hx₀_mem⟩ := Subtype.ext (congrArg (· ^ n) hx₀_eq)
    rw [hxeq, hpow]
  have hbu : ∀ i : Fin q, betaW G X.1 (toV (u i)) = commW x (u i) :=
    fun i => by rw [← hx, betaW_apply]
  have hbz : ∀ j : Fin nu, betaW G X.1 (toV (z j)) = commW x (z j) :=
    fun j => by rw [← hx, betaW_apply]
  unfold w2Map
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  rw [QuotientAddGroup.eq]
  simp_rw [hbu, hbz]
  change -(toW ⟨x₀ ^ n, hx₀_mem⟩ + (∑ i, b i • commW x (u i)) + ∑ j, c j • commW x (z j)) +
      (toW ⟨x ^ n, hx_mem⟩ + (∑ i, b i • commW x (u i)) + ∑ j, c j • commW x (z j)) ∈ U
  rw [hp']
  have hsub :
      -(toW ⟨x ^ n, hx_mem⟩ + n • toW ⟨x⁻¹ * x₀, hdiff⟩ +
          (∑ i, b i • commW x (u i)) + ∑ j, c j • commW x (z j)) +
        (toW ⟨x ^ n, hx_mem⟩ + (∑ i, b i • commW x (u i)) + ∑ j, c j • commW x (z j)) =
      -(n • toW ⟨x⁻¹ * x₀, hdiff⟩) := by abel
  rw [hsub]
  refine U.neg_mem ?_
  exact (mem_w2Subgroup_iff n e u _).mpr ⟨⟨x⁻¹ * x₀, hdiff⟩, fun _ => 1, by simp [commW_one_right]⟩

private lemma w2Map_zero (p : ℕ) {G : Type u} [Group G] {q nu : ℕ}
    (n : ℤ) (hn : (p : ℤ) ∣ n) (b : Fin q → ℤ) (c : Fin nu → ℤ) (e : Fin q → ℤ)
    (u : Fin q → G) (z : Fin nu → G) :
    w2Map p n hn b c e u z 0 = 0 := by
  rw [w2Map_eq_of_lift p n hn b c e u z 0 1 toV_one]
  have h1 : toW ⟨(1 : G) ^ n, zpow_mem_gamma2_of_pTors hn ((toV_one (G := G)).symm ▸ (pTorsSub p (VQuot G)).zero_mem)⟩ = 0 := by
    rw [toW_eq_zero_iff]; simp [(gamma3 G).one_mem]
  rw [h1, zero_add]
  simp [commW_one_left]

private lemma w2Map_mem_pTors (p : ℕ) {G : Type u} [Group G] {q nu : ℕ}
    (n : ℤ) (hn : (p : ℤ) ∣ n) (b : Fin q → ℤ) (c : Fin nu → ℤ) (e : Fin q → ℤ)
    (u : Fin q → G) (z : Fin nu → G) (X : pTorsSub p (VQuot G)) :
    w2Map p n hn b c e u z X ∈ pTorsSub p (Additive (WQuot G) ⧸ w2Subgroup n e u) := by
  obtain ⟨x, hx⟩ := toV_surj X.1
  rw [w2Map_eq_of_lift p n hn b c e u z X x hx]
  change p • QuotientAddGroup.mk' (w2Subgroup n e u) _ = 0
  rw [← map_nsmul]
  change QuotientAddGroup.mk _ = 0
  rw [QuotientAddGroup.eq_zero_iff]
  have hpx : p • toV x = 0 := by rw [hx]; exact AddMonoidHom.mem_ker.mp X.2
  have hxp : x ^ p ∈ gamma2 G := by
    rw [← toV_eq_zero_iff, toV_nsmul, hpx]
  rcases hn with ⟨n', hn'⟩
  have hpow : p • toW ⟨x ^ n, zpow_mem_gamma2_of_pTors ⟨n', hn'⟩ (hx.symm ▸ X.2)⟩ =
      n • toW ⟨x ^ p ^ 1, by simpa using hxp⟩ := by
    rw [← toW_nsmul, ← toW_zpow]
    congr 1; apply Subtype.ext
    simp only [Subgroup.coe_pow, Subgroup.coe_zpow, pow_one, ← zpow_natCast x p,
      ← zpow_natCast (x ^ n) p, ← zpow_mul]
    congr 1; exact mul_comm n (p : ℤ)
  have hcb : ∀ g : G, p • commW x g = 0 := fun g => by
    rw [← betaW_apply, ← AddMonoidHom.smul_apply, ← map_nsmul, hpx, map_zero, AddMonoidHom.zero_apply]
  rw [nsmul_add, nsmul_add, Finset.smul_sum, Finset.smul_sum]
  have hb0 : ∑ i : Fin q, p • (b i • commW x (u i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hcb, smul_zero]
  have hc0 : ∑ j : Fin nu, p • (c j • commW x (z j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hcb, smul_zero]
  rw [hb0, hc0, add_zero, add_zero, hpow]
  exact (mem_w2Subgroup_iff n e u _).mpr ⟨⟨x ^ p ^ 1, by simpa using hxp⟩, fun _ => 1,
    by simp [commW_one_right]⟩

private lemma w2Map_polar (p : ℕ) {G : Type u} [Group G] {q nu : ℕ}
    (n : ℤ) (hn : (p : ℤ) ∣ n) (b : Fin q → ℤ) (c : Fin nu → ℤ) (e : Fin q → ℤ)
    (u : Fin q → G) (z : Fin nu → G) (X Y : pTorsSub p (VQuot G)) :
    w2Map p n hn b c e u z (X + Y) - w2Map p n hn b c e u z X - w2Map p n hn b c e u z Y =
      QuotientAddGroup.mk' (w2Subgroup n e u) ((n * (n - 1) / 2) • betaW G Y.1 X.1) := by
  obtain ⟨x, hx⟩ := toV_surj X.1
  obtain ⟨y, hy⟩ := toV_surj Y.1
  have hxy : toV (x * y) = (X + Y).1 := by rw [toV_mul, hx, hy]; rfl
  have hYX : betaW G Y.1 X.1 = commW y x := by rw [← hx, ← hy, betaW_apply]
  have hx_m : x ^ n ∈ gamma2 G := zpow_mem_gamma2_of_pTors hn (hx.symm ▸ X.2)
  have hy_m : y ^ n ∈ gamma2 G := zpow_mem_gamma2_of_pTors hn (hy.symm ▸ Y.2)
  have hxy_m : (x * y) ^ n ∈ gamma2 G := zpow_mem_gamma2_of_pTors hn (hxy.symm ▸ (X + Y).2)
  rw [w2Map_eq_of_lift p n hn b c e u z (X + Y) (x * y) hxy,
    w2Map_eq_of_lift p n hn b c e u z X x hx,
    w2Map_eq_of_lift p n hn b c e u z Y y hy,
    ← map_sub, ← map_sub]
  congr 1
  rw [toW_mul_zpow_class2 x y n hx_m hy_m hxy_m, hYX]
  simp_rw [commW_mul_left, smul_add, Finset.sum_add_distrib]
  abel

/-- Core `ℕ`-level fibre count on a fixed good `(u, z)` tuple (assuming `p ∣ N.n`). -/
private lemma w2_fibre_count_fixed (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hclass : gamma4 G = ⊥) {k : ℕ} {w : FreeGroup (Fin k)}
    (N : Normalization w) (hn : (p : ℤ) ∣ N.n)
    (u : Fin N.q → G) (z : Fin N.nu → G)
    (hgood : (⨆ i : {i : Fin N.q // ¬ (p : ℤ) ∣ N.e i}, commElemSub (gamma2 G) (u i.1)) = gamma3 G) :
    Nat.card (Additive (WQuot G) ⧸ w2Subgroup N.n N.e u) *
      Nat.card {X : pTorsSub p (VQuot G) // w2Map p N.n hn N.b N.c N.e u z X = 0} *
      Nat.card G ^ N.q ≤
      Nat.card {xv : G × (Fin N.q → G) // evalNF N xv.1 u xv.2 z = 1} := by
  classical
  haveI : (gamma3 G).Normal := gamma3_is_normal G
  haveI : ((gamma3 G).subgroupOf (gamma2 G)).Normal := Subgroup.normal_subgroupOf
  haveI : Finite (VQuot G) := finite_VQuot G
  haveI : Finite (WQuot G) := finite_WQuot G
  haveI : Finite (Additive (WQuot G)) := finite_addWQuot G
  let U := w2Subgroup N.n N.e u
  let I := Nat.card (Additive (WQuot G) ⧸ U)
  let Z0 := {X : pTorsSub p (VQuot G) // w2Map p N.n hn N.b N.c N.e u z X = 0}
  let liftX (X : Z0) : G := (toV_surj X.1.1).choose
  have hliftX (X : Z0) : toV (liftX X) = X.1.1 := (toV_surj X.1.1).choose_spec
  let S1 (X : Z0) := {av : gamma2 G × (Fin N.q → G) // evalNF N (liftX X * av.1.1) u av.2 z = 1}
  -- Inject Σ X : Z0, S1 X into {xv | evalNF = 1}
  let emb : (Σ X : Z0, S1 X) → {xv : G × (Fin N.q → G) // evalNF N xv.1 u xv.2 z = 1} :=
    fun s => ⟨(liftX s.1 * s.2.1.1.1, s.2.1.2), s.2.2⟩
  have hemb : Function.Injective emb := by
    rintro ⟨X₁, ⟨⟨a₁, v₁⟩, h₁⟩⟩ ⟨X₂, ⟨⟨a₂, v₂⟩, h₂⟩⟩ heq
    have hx : liftX X₁ * a₁.1 = liftX X₂ * a₂.1 := congrArg (fun s => s.1.1) heq
    have hv : v₁ = v₂ := congrArg (fun s => s.1.2) heq
    have hX : X₁ = X₂ := by
      apply Subtype.ext; apply Subtype.ext
      have := congrArg toV hx
      rw [toV_mul, toV_mul, (toV_eq_zero_iff a₁.1).mpr a₁.2, (toV_eq_zero_iff a₂.1).mpr a₂.2,
        add_zero, add_zero, hliftX, hliftX] at this
      exact this
    subst hX; subst hv
    have ha : a₁ = a₂ := Subtype.ext (mul_left_cancel hx)
    subst ha; rfl
  haveI := Fintype.ofFinite Z0
  haveI : ∀ X : Z0, Fintype (S1 X) := fun _ => Fintype.ofFinite _
  have hle_sum : ∑ X : Z0, Nat.card (S1 X) ≤
      Nat.card {xv : G × (Fin N.q → G) // evalNF N xv.1 u xv.2 z = 1} := by
    have h1 := Nat.card_le_card_of_injective emb hemb
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at h1
    simpa only [← Nat.card_eq_fintype_card] using h1
  -- Show |S1 X| = I * |G|^q for every X : Z0
  let φU : gamma2 G × (Fin N.q → G) →* Multiplicative U :=
    { toFun := fun av => Multiplicative.ofAdd
        ⟨N.n • toW av.1 + ∑ i : Fin N.q, N.e i • commW (u i) (av.2 i),
         (mem_w2Subgroup_iff N.n N.e u _).mpr ⟨av.1, av.2, rfl⟩⟩
      map_one' := by
        apply Multiplicative.toAdd.injective; apply Subtype.ext
        simp [toW_one, commW_one_right]
      map_mul' := fun ⟨a₁, v₁⟩ ⟨a₂, v₂⟩ => by
        apply Multiplicative.toAdd.injective; apply Subtype.ext
        change N.n • toW (a₁ * a₂) + ∑ i, N.e i • commW (u i) (v₁ i * v₂ i) =
          (N.n • toW a₁ + ∑ i, N.e i • commW (u i) (v₁ i)) +
          (N.n • toW a₂ + ∑ i, N.e i • commW (u i) (v₂ i))
        simp only [toW_mul, commW_mul_right, smul_add, Finset.sum_add_distrib]; abel }
  have hφU : Function.Surjective φU := fun y => by
    obtain ⟨a₀, v, hav⟩ := (mem_w2Subgroup_iff N.n N.e u (Multiplicative.toAdd y).1).mp
      (Multiplicative.toAdd y).2
    exact ⟨(a₀, v), Multiplicative.toAdd.injective (Subtype.ext hav)⟩
  let Idx := {i : Fin N.q // ¬ (p : ℤ) ∣ N.e i}
  let ψD : (Idx → gamma2 G) →* DQuot G hclass :=
    { toFun := fun a => ∏ i : Idx, (mkD hclass (comm (u i.1) (a i).1) (comm_mem_g3_right _ (a i).2)) ^ N.e i.1
      map_one' := by
        refine Finset.prod_eq_one fun i _ => ?_
        have h1 : mkD hclass (comm (u i.1) (1 : G)) (comm_mem_g3_right _ (gamma2 G).one_mem) = 1 :=
          extD (comm_one_right _)
        change (mkD hclass (comm (u i.1) 1) (comm_mem_g3_right _ (gamma2 G).one_mem)) ^ N.e i.1 = 1
        rw [h1, one_zpow]
      map_mul' := fun a₁ a₂ => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← mul_zpow]; congr 1
        apply extD
        rw [valD_mul, valD_mkD, valD_mkD, valD_mkD]
        change comm (u i.1) ((a₁ i).1 * (a₂ i).1) = comm (u i.1) (a₁ i).1 * comm (u i.1) (a₂ i).1
        rw [comm_swap ((a₁ i).1 * (a₂ i).1) (u i.1), class3_comm_mul_left hclass (a₁ i).2,
          mul_inv_rev, ← comm_swap (a₁ i).1 (u i.1), ← comm_swap (a₂ i).1 (u i.1)]
        exact class3_gamma3_central hclass (comm_mem_g3_right _ (a₂ i).2) _ }
  have hψD : Function.Surjective ψD := by
    let valHom : DQuot G hclass →* G :=
      { toFun := valD
        map_one' := valD_one
        map_mul' := valD_mul }
    let H : Subgroup G := ψD.range.map valHom
    have hH_top : gamma3 G ≤ H := by
      rw [← hgood, iSup_le_iff]; intro i
      rw [commElemSub, Subgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      have hmem : comm (u i.1) a ^ N.e i.1 ∈ H := by
        let upd : Idx → gamma2 G := Function.update (1 : Idx → gamma2 G) i ⟨a, ha⟩
        refine ⟨ψD upd, ⟨_, rfl⟩, ?_⟩
        change valD (∏ j : Idx, (mkD hclass (comm (u j.1) (upd j).1)
          (comm_mem_g3_right _ (upd j).2)) ^ N.e j.1) = comm (u i.1) a ^ N.e i.1
        rw [Finset.prod_eq_single i]
        · rw [valD_zpow, valD_mkD]; simp [upd]
        · intro j _ hji
          have h1 : mkD hclass (comm (u j.1) (upd j).1)
              (comm_mem_g3_right _ (upd j).2) = 1 :=
            extD (by simp [upd, valD_mkD, valD_one, Function.update_of_ne hji, comm_one_right])
          rw [h1, one_zpow]
        · intro ha'; exact absurd (Finset.mem_univ i) ha'
      have hu : comm (u i.1) a ∈ H := isPGroup_mem_of_zpow_mem hpG i.2 hmem
      rw [comm_swap]; exact H.inv_mem hu
    intro d
    obtain ⟨d', ⟨a, ha⟩, hd'⟩ := hH_top (valD_mem d)
    exact ⟨a, by rw [ha]; exact extD hd'⟩
  have hcard_S1 : ∀ X : Z0, Nat.card (S1 X) = I * Nat.card G ^ N.q := by
    intro X
    let x₀ := liftX X
    have hxn : x₀ ^ N.n ∈ gamma2 G := zpow_mem_gamma2_of_pTors hn (hliftX X ▸ X.1.2)
    let c₀ : Additive (WQuot G) :=
      toW ⟨x₀ ^ N.n, hxn⟩ +
      (∑ i : Fin N.q, N.b i • commW x₀ (u i)) +
      (∑ j : Fin N.nu, N.c j • commW x₀ (z j))
    have hc₀ : c₀ ∈ U := by
      have h0 := X.2
      rw [w2Map_eq_of_lift p N.n hn N.b N.c N.e u z X.1 x₀ (hliftX X)] at h0
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    let SD := {av : gamma2 G × (Fin N.q → G) // evalNF N (x₀ * av.1.1) u av.2 z ∈ gamma3 G}
    have hSD_eq : ∀ av : gamma2 G × (Fin N.q → G),
        evalNF N (x₀ * av.1.1) u av.2 z ∈ gamma3 G ↔
          φU av = Multiplicative.ofAdd ⟨-c₀, U.neg_mem hc₀⟩ := by
      intro av
      have hxa : toV (x₀ * av.1.1) = X.1.1 := by
        rw [toV_mul, (toV_eq_zero_iff av.1.1).mpr av.1.2, add_zero, hliftX]
      have hxan : (x₀ * av.1.1) ^ N.n ∈ gamma2 G := zpow_mem_gamma2_of_pTors hn (hxa.symm ▸ X.1.2)
      have ht : evalWord N.tail (pack N (x₀ * av.1.1) u av.2 z) ∈ gamma3 G :=
        map_mem_gamma3 (FreeGroup.lift _) (triple_mem_gamma3 N.hTail)
      obtain ⟨hv, htw⟩ := toW_eval_shift hclass w N x₀ av.1 u av.2 z hxn hxan _ ht
      unfold evalNF
      change (⟨_, hv⟩ : gamma2 G).1 ∈ gamma3 G ↔ _
      rw [← toW_eq_zero_iff, htw]
      constructor
      · intro h
        apply Multiplicative.toAdd.injective; apply Subtype.ext
        change N.n • toW av.1 + ∑ i, N.e i • commW (u i) (av.2 i) = -c₀
        apply eq_neg_of_add_eq_zero_right
        simpa only [c₀, add_assoc] using h
      · intro h
        have h1 : N.n • toW av.1 + ∑ i, N.e i • commW (u i) (av.2 i) = -c₀ :=
          congrArg Subtype.val (Multiplicative.toAdd.congr_arg h)
        have h2 : c₀ + (N.n • toW av.1 + ∑ i, N.e i • commW (u i) (av.2 i)) = 0 := by
          rw [h1, add_neg_cancel]
        simpa only [c₀, add_assoc] using h2
    have hcard_SD : Nat.card SD = Nat.card φU.ker := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hSD_eq)]
      exact natCard_fibre_mulHom φU hφU _
    have hSD_mul : Nat.card SD * Nat.card U = Nat.card (gamma2 G) * Nat.card G ^ N.q := by
      rw [hcard_SD, mul_comm]
      have h := natCard_domain_eq_range_mul_ker φU hφU
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_fun,
        Nat.card_eq_fintype_card (α := Fin N.q), Fintype.card_fin] at h
      exact h.symm
    -- Shift (a₀, v) ↦ (a₀, shiftV v a)
    let shiftV (v : Fin N.q → G) (a : Idx → gamma2 G) : Fin N.q → G :=
      fun j => if hj : ¬ (p : ℤ) ∣ N.e j then v j * (a ⟨j, hj⟩).1 else v j
    have heval_shift : ∀ (av : gamma2 G × (Fin N.q → G)) (a : Idx → gamma2 G),
        evalNF N (x₀ * av.1.1) u (shiftV av.2 a) z =
          evalNF N (x₀ * av.1.1) u av.2 z * valD (ψD a) := by
      intro av a
      have ht_eq : evalWord N.tail (pack N (x₀ * av.1.1) u (shiftV av.2 a) z) =
          evalWord N.tail (pack N (x₀ * av.1.1) u av.2 z) := by
        let da : Fin N.q → G :=
          fun j => if hj : ¬ (p : ℤ) ∣ N.e j then (a ⟨j, hj⟩).1 else 1
        have hp_eq : pack N (x₀ * av.1.1) u (shiftV av.2 a) z =
            fun l => pack N (x₀ * av.1.1) u av.2 z l * pack N 1 (fun _ => 1) da (fun _ => 1) l := by
          funext l; dsimp only [pack, shiftV, da]
          split_ifs <;> simp
        rw [hp_eq]
        have hda : ∀ j : Fin N.q, da j ∈ gamma2 G := fun j => by
          dsimp only [da]
          by_cases hj : ¬ (p : ℤ) ∣ N.e j
          · rw [dif_pos hj]; exact (a ⟨j, hj⟩).2
          · rw [dif_neg hj]; exact (gamma2 G).one_mem
        refine eval_triple_shift hclass N.hTail _ _ fun l => ?_
        dsimp only [pack]
        split_ifs
        · exact (gamma2 G).one_mem
        · exact (gamma2 G).one_mem
        · exact hda _
        · exact (gamma2 G).one_mem
      let factor (j : Fin N.q) : G :=
        if hj : ¬ (p : ℤ) ∣ N.e j then comm (u j) (a ⟨j, hj⟩).1 ^ N.e j else 1
      have hfac_mem : ∀ j, factor j ∈ gamma3 G := fun j => by
        dsimp only [factor]; by_cases hj : ¬ (p : ℤ) ∣ N.e j
        · simp only [hj, ↓reduceDIte]; exact (gamma3 G).zpow_mem (comm_mem_g3_right _ (a ⟨j, hj⟩).2) _
        · simp only [hj, ↓reduceDIte]; exact (gamma3 G).one_mem
      have hterm : ∀ j : Fin N.q,
          comm (u j) (shiftV av.2 a j) ^ N.e j = comm (u j) (av.2 j) ^ N.e j * factor j := by
        intro j; dsimp only [shiftV, factor]; by_cases hj : ¬ (p : ℤ) ∣ N.e j
        · simp only [hj, ↓reduceDIte]
          exact ((lemma_N0_4 hclass).2.2.2.1 (u j) (av.2 j) (a ⟨j, hj⟩).1 (a ⟨j, hj⟩).2 (N.e j)).2.2
        · simp only [hj, ↓reduceDIte, mul_one]
      have hlist_split : ∀ (m : ℕ) (f c : Fin m → G), (∀ j, c j ∈ gamma3 G) →
          (List.ofFn fun j => f j * c j).prod = (List.ofFn f).prod * (List.ofFn c).prod := by
        intro m f c hc
        induction m with
        | zero => simp
        | succ m ih =>
          simp only [List.ofFn_succ, List.prod_cons, ih (fun j => f j.succ) (fun j => c j.succ) (fun j => hc j.succ)]
          have hcent := class3_gamma3_central hclass (hc 0) (List.ofFn fun j => f j.succ).prod
          rw [mul_assoc (f 0), ← mul_assoc (c 0), hcent, mul_assoc, mul_assoc]
      have hprod_fac : (List.ofFn factor).prod = valD (ψD a) := by
        let fm : Fin N.q → DQuot G hclass := fun j => mkD hclass (factor j) (hfac_mem j)
        have h1 : (List.ofFn factor).prod = valD (List.ofFn fm).prod := by
          rw [valD_list_prod, List.map_ofFn]; rfl
        rw [h1, Fin.prod_ofFn]
        congr 1
        change ∏ j : Fin N.q, fm j =
          ∏ i : Idx, (mkD hclass (comm (u i.1) (a i).1) (comm_mem_g3_right _ (a i).2)) ^ N.e i.1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N.q => ¬ (p : ℤ) ∣ N.e j)]
        have hnot : ∏ j ∈ Finset.univ.filter (fun j : Fin N.q => ¬ ¬ (p : ℤ) ∣ N.e j), fm j = 1 := by
          refine Finset.prod_eq_one fun j hj => extD ?_
          have h2 : ¬ (¬ (p : ℤ) ∣ N.e j) := (Finset.mem_filter.mp hj).2
          change factor j = 1
          dsimp only [factor]; rw [dif_neg h2]
        rw [hnot, mul_one]
        refine (Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_).symm
        · intro i _; simp [i.2]
        · intro i₁ _ i₂ _ h; exact Subtype.ext h
        · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
        · intro i _; apply extD; rw [valD_zpow, valD_mkD]; change comm (u i.1) (a i).1 ^ N.e i.1 = factor i.1
          dsimp only [factor]; rw [dif_pos i.2]
      have hcent_psi := class3_gamma3_central hclass (valD_mem (ψD a))
        (evalWord N.tail (pack N (x₀ * av.1.1) u av.2 z))
      simp only [evalNF, ht_eq, hterm]
      rw [hlist_split _ _ _ hfac_mem, hprod_fac]
      have hassoc :
          (x₀ * av.1.1) ^ N.n * (List.ofFn fun i => comm (x₀ * av.1.1) (u i) ^ N.b i).prod *
            (List.ofFn fun j => comm (x₀ * av.1.1) (z j) ^ N.c j).prod *
            ((List.ofFn fun i => comm (u i) (av.2 i) ^ N.e i).prod * valD (ψD a)) *
            evalWord N.tail (pack N (x₀ * av.1.1) u av.2 z) =
          (x₀ * av.1.1) ^ N.n * (List.ofFn fun i => comm (x₀ * av.1.1) (u i) ^ N.b i).prod *
            (List.ofFn fun j => comm (x₀ * av.1.1) (z j) ^ N.c j).prod *
            (List.ofFn fun i => comm (u i) (av.2 i) ^ N.e i).prod *
            (valD (ψD a) * evalWord N.tail (pack N (x₀ * av.1.1) u av.2 z)) := by group
      rw [hassoc, hcent_psi]; group
    -- Double count Pairs = {p : SD × (Idx → gamma2 G) // evalNF ... shiftV = 1}
    let Pairs := {s : SD × (Idx → gamma2 G) // evalNF N (x₀ * s.1.1.1.1) u (shiftV s.1.1.2 s.2) z = 1}
    have hP1 : Nat.card Pairs = Nat.card SD * Nat.card ψD.ker := by
      let e1 : Pairs ≃ Σ av : SD,
          {a : Idx → gamma2 G // ψD a = (mkD hclass (evalNF N (x₀ * av.1.1.1) u av.1.2 z) av.2)⁻¹} :=
        { toFun := fun s => ⟨s.1.1, ⟨s.1.2, by
            apply eq_inv_of_mul_eq_one_right
            apply extD
            rw [valD_mul, valD_mkD, valD_one, ← heval_shift]
            exact s.2⟩⟩
          invFun := fun s => ⟨(s.1, s.2.1), by
            rw [heval_shift]
            have h1 : mkD hclass (evalNF N (x₀ * s.1.1.1.1) u s.1.1.2 z) s.1.2 * ψD s.2.1 = 1 := by
              rw [s.2.2, mul_inv_cancel]
            have h2 := congrArg valD h1
            rwa [valD_mul, valD_mkD, valD_one] at h2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      haveI := Fintype.ofFinite SD
      haveI := Fintype.ofFinite (Idx → gamma2 G)
      rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hfib : ∀ av : SD,
          Fintype.card {a : Idx → gamma2 G // ψD a = (mkD hclass (evalNF N (x₀ * av.1.1.1) u av.1.2 z) av.2)⁻¹} =
            Nat.card ψD.ker := fun av => by
        rw [← Nat.card_eq_fintype_card]
        exact natCard_fibre_mulHom ψD hψD _
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    have hP2 : Nat.card Pairs = Nat.card (Idx → gamma2 G) * Nat.card (S1 X) := by
      have hsh_cancel : ∀ (v : Fin N.q → G) (a : Idx → gamma2 G), shiftV (shiftV v a⁻¹) a = v := by
        intro v a; funext j; dsimp only [shiftV]
        by_cases hj : ¬ (p : ℤ) ∣ N.e j
        · rw [dif_pos hj, dif_pos hj, Pi.inv_apply, Subgroup.coe_inv, inv_mul_cancel_right]
        · rw [dif_neg hj, dif_neg hj]
      have hsh_cancel' : ∀ (v : Fin N.q → G) (a : Idx → gamma2 G), shiftV (shiftV v a) a⁻¹ = v := by
        intro v a; funext j; dsimp only [shiftV]
        by_cases hj : ¬ (p : ℤ) ∣ N.e j
        · rw [dif_pos hj, dif_pos hj, Pi.inv_apply, Subgroup.coe_inv, mul_inv_cancel_right]
        · rw [dif_neg hj, dif_neg hj]
      let e2 : Pairs ≃ (Idx → gamma2 G) × S1 X :=
        { toFun := fun s => (s.1.2, ⟨(s.1.1.1.1, shiftV s.1.1.1.2 s.1.2), s.2⟩)
          invFun := fun s => ⟨(⟨(s.2.1.1, shiftV s.2.1.2 s.1⁻¹), by
            have h1 := heval_shift (s.2.1.1, shiftV s.2.1.2 s.1⁻¹) s.1
            rw [hsh_cancel, s.2.2] at h1
            have h2 : evalNF N (x₀ * s.2.1.1.1) u (shiftV s.2.1.2 s.1⁻¹) z = (valD (ψD s.1))⁻¹ :=
              eq_inv_of_mul_eq_one_left h1.symm
            rw [h2]; exact (gamma3 G).inv_mem (valD_mem (ψD s.1))⟩, s.1), by
            dsimp only; rw [hsh_cancel]; exact s.2.2⟩
          left_inv := fun ⟨⟨⟨⟨_, v⟩, _⟩, idx⟩, _⟩ =>
            Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (hsh_cancel' v idx))) rfl)
          right_inv := fun ⟨idx, ⟨⟨_, v⟩, _⟩⟩ =>
            Prod.ext rfl (Subtype.ext (Prod.ext rfl (hsh_cancel v idx))) }
      rw [Nat.card_congr e2, Nat.card_prod]
    have hψ_card : Nat.card (Idx → gamma2 G) = Nat.card (gamma3 G) * Nat.card ψD.ker :=
      natCard_domain_eq_range_mul_ker ψD hψD
    have hS1_mul : Nat.card (S1 X) * Nat.card (gamma3 G) = Nat.card SD := by
      have hpos : 0 < Nat.card ψD.ker := natCard_pos_of_nonempty
      have h := hP2.symm.trans hP1
      rw [hψ_card] at h
      have h' : (Nat.card (S1 X) * Nat.card (gamma3 G)) * Nat.card ψD.ker =
          Nat.card SD * Nat.card ψD.ker := by linarith
      exact Nat.eq_of_mul_eq_mul_right hpos h'
    have hW_card : Nat.card (WQuot G) = I * Nat.card U := by
      have h := natCard_domain_eq_range_mul_ker_add (QuotientAddGroup.mk' U)
        (QuotientAddGroup.mk'_surjective U)
      rw [QuotientAddGroup.ker_mk', Nat.card_congr Additive.toMul] at h
      exact h
    have hA_card : Nat.card (gamma2 G) = Nat.card (WQuot G) * Nat.card (gamma3 G) :=
      (natCard_group_factor G).1
    have hposDU : 0 < Nat.card (gamma3 G) * Nat.card U :=
      mul_pos natCard_pos_of_nonempty natCard_pos_of_nonempty
    have htot : Nat.card (S1 X) * (Nat.card (gamma3 G) * Nat.card U) =
        (I * Nat.card G ^ N.q) * (Nat.card (gamma3 G) * Nat.card U) := by
      calc Nat.card (S1 X) * (Nat.card (gamma3 G) * Nat.card U)
          = (Nat.card (S1 X) * Nat.card (gamma3 G)) * Nat.card U := by ring
        _ = Nat.card SD * Nat.card U := by rw [hS1_mul]
        _ = Nat.card (gamma2 G) * Nat.card G ^ N.q := hSD_mul
        _ = (I * Nat.card G ^ N.q) * (Nat.card (gamma3 G) * Nat.card U) := by
            rw [hA_card, hW_card]; ring
    exact Nat.eq_of_mul_eq_mul_right hposDU htot
  calc I * Nat.card Z0 * Nat.card G ^ N.q
      = ∑ _X : Z0, (I * Nat.card G ^ N.q) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]; ring
    _ = ∑ X : Z0, Nat.card (S1 X) := Finset.sum_congr rfl fun X _ => (hcard_S1 X).symm
    _ ≤ Nat.card {xv : G × (Fin N.q → G) // evalNF N xv.1 u xv.2 z = 1} := hle_sum

/-- Averaging `w2_fibre_count_fixed` over all good `(u, z)` tuples (handles `ρ_{q₁} = 0` without
division). -/
private lemma w2_average_bound (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hclass : gamma4 G = ⊥) {k : ℕ} {w : FreeGroup (Fin k)}
    (N : Normalization w) (hn : (p : ℤ) ∣ N.n) (K : ℕ)
    (hK : ∀ (u : Fin N.q → G) (z : Fin N.nu → G),
      (⨆ i : {i : Fin N.q // ¬ (p : ℤ) ∣ N.e i}, commElemSub (gamma2 G) (u i.1)) = gamma3 G →
      K ≤ Nat.card (Additive (WQuot G) ⧸ w2Subgroup N.n N.e u) *
        Nat.card {X : pTorsSub p (VQuot G) // w2Map p N.n hn N.b N.c N.e u z X = 0}) :
    (K : ℚ) * rhoG G (unitPairs p N) ≤
      (Nat.card G : ℚ) * ((idFibreCard (G := G) w : ℚ) / (Nat.card G : ℚ) ^ k) := by
  classical
  let Idx := {i : Fin N.q // ¬ (p : ℤ) ∣ N.e i}
  let Good (uz : (Fin N.q → G) × (Fin N.nu → G)) : Prop :=
    (⨆ i : Idx, commElemSub (gamma2 G) (uz.1 i.1)) = gamma3 G
  have hle_fib : K * Nat.card {uz // Good uz} * Nat.card G ^ N.q ≤ idFibreCard (G := G) w := by
    rw [idFibreCard_eq_evalNF hclass N]
    let emb : (Σ uz : {uz // Good uz}, {xv : G × (Fin N.q → G) // evalNF N xv.1 uz.1.1 xv.2 uz.1.2 = 1}) →
        {t : G × (Fin N.q → G) × (Fin N.q → G) × (Fin N.nu → G) // evalNF N t.1 t.2.1 t.2.2.1 t.2.2.2 = 1} :=
      fun s => ⟨(s.2.1.1, s.1.1.1, s.2.1.2, s.1.1.2), s.2.2⟩
    have hemb : Function.Injective emb := by
      rintro ⟨⟨⟨u₁, z₁⟩, _⟩, ⟨⟨x₁, v₁⟩, _⟩⟩ ⟨⟨⟨u₂, z₂⟩, _⟩, ⟨⟨x₂, v₂⟩, _⟩⟩ h
      have hx : x₁ = x₂ := congrArg (fun s => s.1.1) h
      have hu : u₁ = u₂ := congrArg (fun s => s.1.2.1) h
      have hv : v₁ = v₂ := congrArg (fun s => s.1.2.2.1) h
      have hz : z₁ = z₂ := congrArg (fun s => s.1.2.2.2) h
      subst hx; subst hu; subst hv; subst hz; rfl
    haveI := Fintype.ofFinite {uz // Good uz}
    haveI : ∀ uz : {uz // Good uz}, Fintype {xv : G × (Fin N.q → G) // evalNF N xv.1 uz.1.1 xv.2 uz.1.2 = 1} :=
      fun _ => Fintype.ofFinite _
    have h1 := Nat.card_le_card_of_injective emb hemb
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at h1
    simp_rw [← Nat.card_eq_fintype_card] at h1
    refine le_trans ?_ h1
    calc K * Nat.card {uz // Good uz} * Nat.card G ^ N.q
        = ∑ _uz : {uz // Good uz}, K * Nat.card G ^ N.q := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]; ring
      _ ≤ ∑ uz : {uz // Good uz}, Nat.card {xv : G × (Fin N.q → G) // evalNF N xv.1 uz.1.1 xv.2 uz.1.2 = 1} := by
          refine Finset.sum_le_sum fun uz _ => ?_
          exact le_trans (Nat.mul_le_mul_right _ (hK uz.1.1 uz.1.2 uz.2))
            (w2_fibre_count_fixed p hpG hclass N hn uz.1.1 uz.1.2 uz.2)
  -- Relate |{uz // Good uz}| / |G^{q + nu}| to rhoG G (unitPairs p N)
  have hS_card : Fintype.card Idx = unitPairs p N := by
    rw [unitPairs, Fintype.card_subtype]
  let eIdx : Fin (unitPairs p N) ≃ Idx := (Fintype.equivFinOfCardEq hS_card).symm
  let proj : ((Fin N.q → G) × (Fin N.nu → G)) →* (Fin (unitPairs p N) → G) :=
    { toFun := fun uz i => uz.1 (eIdx i).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hproj : Function.Surjective proj := fun f => by
    refine ⟨(fun j => if hj : ¬ (p : ℤ) ∣ N.e j then f (eIdx.symm ⟨j, hj⟩) else 1, fun _ => 1),
      funext fun i => ?_⟩
    simp [proj, (eIdx i).2]
  have hGood_iff : ∀ uz, Good uz ↔
      (⨆ i : Fin (unitPairs p N), commElemSub (gamma2 G) (proj uz i)) = gamma3 G := by
    intro uz; unfold Good; simp only [proj, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← Equiv.iSup_comp eIdx]
  have hpre := natCard_preimage_mulHom proj hproj
    (fun f => (⨆ i : Fin (unitPairs p N), commElemSub (gamma2 G) (f i)) = gamma3 G)
  have hdom := natCard_domain_eq_range_mul_ker proj hproj
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hGood_iff)] at hpre
  have hratio : (Nat.card {uz // Good uz} : ℚ) / (Nat.card G : ℚ) ^ (N.q + N.nu) =
      rhoG G (unitPairs p N) := by
    unfold rhoG
    have hc_dom : Nat.card ((Fin N.q → G) × (Fin N.nu → G)) = Nat.card G ^ (N.q + N.nu) := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin N.q),
        Nat.card_eq_fintype_card (α := Fin N.nu), Fintype.card_fin, Fintype.card_fin, pow_add]
    have hGpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr natCard_pos_of_nonempty
    have hTpos : (0 : ℚ) < Nat.card (Fin (unitPairs p N) → G) :=
      Nat.cast_pos.mpr natCard_pos_of_nonempty
    rw [div_eq_div_iff (pow_ne_zero _ (ne_of_gt hGpos)) (ne_of_gt hTpos)]
    rw [← Nat.cast_pow, ← hc_dom]
    have hnat : Nat.card {uz // Good uz} * Nat.card (Fin (unitPairs p N) → G) =
        Nat.card {u : Fin (unitPairs p N) → G // (⨆ i, commElemSub (gamma2 G) (u i)) = gamma3 G} *
          Nat.card ((Fin N.q → G) × (Fin N.nu → G)) := by
      rw [hpre, hdom]; ring
    exact_mod_cast hnat
  rw [← hratio]
  have hGpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr natCard_pos_of_nonempty
  have hfib_q : (K : ℚ) * (Nat.card {uz // Good uz} : ℚ) * (Nat.card G : ℚ) ^ N.q ≤
      (idFibreCard (G := G) w : ℚ) := by exact_mod_cast hle_fib
  have hpow_k : (Nat.card G : ℚ) ^ k =
      (Nat.card G : ℚ) * (Nat.card G : ℚ) ^ N.q * (Nat.card G : ℚ) ^ (N.q + N.nu) := by
    rw [← pow_succ', ← pow_add]; congr 1; have := N.hk; omega
  rw [hpow_k]
  have hq : (K : ℚ) * ((Nat.card {uz // Good uz} : ℚ) / (Nat.card G : ℚ) ^ (N.q + N.nu)) ≤
      (idFibreCard (G := G) w : ℚ) / ((Nat.card G : ℚ) ^ N.q * (Nat.card G : ℚ) ^ (N.q + N.nu)) := by
    rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hGpos _) (mul_pos (pow_pos hGpos _) (pow_pos hGpos _))]
    nlinarith [pow_pos hGpos (N.q + N.nu)]
  refine le_trans hq ?_
  field_simp [ne_of_gt hGpos]; exact le_rfl

/-! ### Theorem W2 -/

private lemma dvd_choose_two {p : ℕ} [hp : Fact p.Prime] {n : ℤ} (hn : (p : ℤ) ∣ n)
    (hc : 3 ≤ p ∨ (p = 2 ∧ (4 : ℤ) ∣ n)) : (p : ℤ) ∣ n * (n - 1) / 2 := by
  rcases hc with hp3 | ⟨rfl, ⟨m, rfl⟩⟩
  · rcases hn with ⟨n', rfl⟩
    have hcop : IsCoprime (p : ℤ) 2 := by
      have hnd : ¬ (p : ℤ) ∣ (2 : ℤ) := by
        intro h
        have h1 : p ∣ 2 := Int.ofNat_dvd.mp h
        have h2 : p ≤ 2 := Nat.le_of_dvd (by decide) h1
        omega
      simpa [pow_one] using (isCoprime_int_pow (p := p) hnd 1).symm
    have h2dvd : (2 : ℤ) ∣ (p : ℤ) * n' * ((p : ℤ) * n' - 1) := by
      rcases Int.even_or_odd ((p : ℤ) * n') with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * ((p : ℤ) * n' - 1), by rw [ht]; ring⟩
      · exact ⟨(p : ℤ) * n' * t, by rw [ht]; ring⟩
    have h2' : (2 : ℤ) ∣ n' * ((p : ℤ) * n' - 1) :=
      hcop.symm.dvd_of_dvd_mul_left (by simpa [mul_assoc] using h2dvd)
    rcases h2' with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : (p : ℤ) * n' * ((p : ℤ) * n' - 1) = 2 * ((p : ℤ) * t) := by
      rw [mul_assoc, ht]; ring
    omega
  · refine ⟨m * (4 * m - 1), ?_⟩
    have h : 4 * m * (4 * m - 1) = 2 * (2 * (m * (4 * m - 1))) := by ring
    rw [h]; omega

private lemma w2_IM_case1 (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    {q nu : ℕ} (n : ℤ) (hn : (p : ℤ) ∣ n) (b : Fin q → ℤ) (c : Fin nu → ℤ) (e : Fin q → ℤ)
    (u : Fin q → G) (z : Fin nu → G) (hc : 3 ≤ p ∨ (p = 2 ∧ (4 : ℤ) ∣ n)) :
    p ^ vRank p G ≤
      Nat.card (Additive (WQuot G) ⧸ w2Subgroup n e u) *
        Nat.card {X : pTorsSub p (VQuot G) // w2Map p n hn b c e u z X = 0} := by
  haveI : Finite (VQuot G) := finite_VQuot G
  haveI : Finite (WQuot G) := finite_WQuot G
  haveI : Finite (Additive (WQuot G)) := finite_addWQuot G
  haveI : Finite (Additive (WQuot G) ⧸ w2Subgroup n e u) := Quotient.finite _
  let U := w2Subgroup n e u
  let f : pTorsSub p (VQuot G) →+ Additive (WQuot G) ⧸ U :=
    { toFun := w2Map p n hn b c e u z
      map_zero' := w2Map_zero p n hn b c e u z
      map_add' := fun X Y => by
        have hpol := w2Map_polar p n hn b c e u z X Y
        obtain ⟨t, ht⟩ := dvd_choose_two hn hc
        have hpY : p • Y.1 = 0 := AddMonoidHom.mem_ker.mp Y.2
        have hbeta0 : (n * (n - 1) / 2) • betaW G Y.1 X.1 = 0 := by
          rw [ht, mul_comm, mul_zsmul, natCast_zsmul, ← AddMonoidHom.smul_apply, ← map_nsmul,
            hpY, map_zero, AddMonoidHom.zero_apply, smul_zero]
        rw [hbeta0, map_zero] at hpol
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_assoc, add_comm] using hpol) }
  have hdom := natCard_domain_eq_range_mul_ker_add f.rangeRestrict f.rangeRestrict_surjective
  have hker : Nat.card f.rangeRestrict.ker =
      Nat.card {X : pTorsSub p (VQuot G) // w2Map p n hn b c e u z X = 0} := by
    apply Nat.card_congr
    refine
      { toFun := fun X => ⟨X.1, congrArg Subtype.val (AddMonoidHom.mem_ker.mp X.2)⟩
        invFun := fun X => ⟨X.1, AddMonoidHom.mem_ker.mpr (Subtype.ext X.2)⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  have hrng : Nat.card f.range ≤ Nat.card (Additive (WQuot G) ⧸ U) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [← natCard_vTors_eq p G, hdom, hker]
  exact Nat.mul_le_mul_right _ hrng

private lemma w2_IM_case2 {G : Type u} [Group G] [Finite G] (hpG : IsPGroup 2 G)
    {q nu : ℕ} (n : ℤ) (hn : (2 : ℤ) ∣ n) (b : Fin q → ℤ) (c : Fin nu → ℤ) (e : Fin q → ℤ)
    (u : Fin q → G) (z : Fin nu → G) :
    2 ^ ((vRank 2 G + s2Rank G + 1) / 2) ≤
      Nat.card (Additive (WQuot G) ⧸ w2Subgroup n e u) *
        Nat.card {X : pTorsSub 2 (VQuot G) // w2Map 2 n hn b c e u z X = 0} := by
  haveI : Finite (VQuot G) := finite_VQuot G
  haveI : Finite (WQuot G) := finite_WQuot G
  haveI : Finite (Additive (WQuot G)) := finite_addWQuot G
  let U := w2Subgroup n e u
  let Q := Additive (WQuot G) ⧸ U
  letI : Finite Q := Quotient.finite _
  let S := pTorsSub 2 Q
  let V2 := pTorsSub 2 (VQuot G)
  letI : Module (ZMod 2) V2 := AddCommGroup.zmodModule fun x => Subtype.ext (AddMonoidHom.mem_ker.mp x.2)
  letI : Module (ZMod 2) S := AddCommGroup.zmodModule fun x => Subtype.ext (AddMonoidHom.mem_ker.mp x.2)
  letI : Module.Finite (ZMod 2) V2 := Module.Finite.of_finite
  letI : Module.Finite (ZMod 2) S := Module.Finite.of_finite
  let f : V2 → S := fun X => ⟨w2Map 2 n hn b c e u z X, w2Map_mem_pTors 2 n hn b c e u z X⟩
  have hf0 : f 0 = 0 := Subtype.ext (w2Map_zero 2 n hn b c e u z)
  have hf_add_B1 : ∀ (X Y : V2), Y.1 ∈ pMulSub 2 (VQuot G) → f (X + Y) = f X + f Y := by
    intro X Y ⟨v, hv⟩
    apply Subtype.ext
    have hpol := w2Map_polar 2 n hn b c e u z X Y
    have hpX : 2 • X.1 = 0 := AddMonoidHom.mem_ker.mp X.2
    have hbeta0 : betaW G Y.1 X.1 = 0 := by
      rw [← hv]; change betaW G (2 • v) X.1 = 0
      rw [map_nsmul, AddMonoidHom.smul_apply, ← map_nsmul, hpX, map_zero]
    rw [hbeta0, smul_zero, map_zero] at hpol
    change w2Map 2 n hn b c e u z (X + Y) = w2Map 2 n hn b c e u z X + w2Map 2 n hn b c e u z Y
    exact eq_of_sub_eq_zero (by rw [← sub_sub]; exact hpol)
  -- B₁ = 2V ∩ V[2] as a submodule of V₂
  let B₁ : Submodule (ZMod 2) V2 :=
    { carrier := {Y | Y.1 ∈ pMulSub 2 (VQuot G)}
      zero_mem' := (pMulSub 2 (VQuot G)).zero_mem
      add_mem' := fun ha hb => (pMulSub 2 (VQuot G)).add_mem ha hb
      smul_mem' := fun c x hx => by
        change (c • x).1 ∈ pMulSub 2 (VQuot G)
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact (pMulSub 2 (VQuot G)).nsmul_mem hx c.val }
  have hB1_dim : Module.finrank (ZMod 2) B₁ = s2Rank G := by
    let S2 : AddSubgroup (VQuot G) := pMulSub 2 (VQuot G) ⊓ pTorsSub 2 (VQuot G)
    letI : Module (ZMod 2) S2 := AddCommGroup.zmodModule fun x => Subtype.ext x.2.2
    let eAdd : B₁ ≃+ S2 :=
      { toFun := fun y => ⟨y.1.1, y.2, y.1.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl
        map_add' := fun _ _ => rfl }
    let heq : B₁ ≃ₗ[ZMod 2] S2 :=
      { toFun := eAdd
        invFun := eAdd.symm
        left_inv := eAdd.left_inv
        right_inv := eAdd.right_inv
        map_add' := eAdd.map_add
        map_smul' := fun c x => by
          rw [RingHom.id_apply, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul,
            Nat.cast_smul_eq_nsmul]
          exact map_nsmul eAdd c.val x }
    exact heq.finrank_eq
  -- Restrict f to B₁ as an 𝔽₂-linear map; T_B := f(B₁) (distinct from triple-commutator tail T)
  let fB : B₁ →ₗ[ZMod 2] S :=
    ({ toFun := fun y => f y.1
       map_zero' := hf0
       map_add' := fun y₁ y₂ => hf_add_B1 y₁.1 y₂.1 y₂.2 } : B₁ →+ S).toZModLinearMap 2
  let T_B : Submodule (ZMod 2) S := LinearMap.range fB
  let d := vRank 2 G
  let s₂ := s2Rank G
  let s := Module.finrank (ZMod 2) S
  let b_dim := Module.finrank (ZMod 2) T_B
  let k_dim := Module.finrank (ZMod 2) (S ⧸ T_B)
  have hd_eq : Module.finrank (ZMod 2) V2 = d := finrank_vTors_eq 2 G _
  have hs₂_le : s₂ ≤ d := by
    dsimp only [s₂]; rw [← hB1_dim, ← hd_eq]; exact Submodule.finrank_le B₁
  have hrank_fB : b_dim + Module.finrank (ZMod 2) (LinearMap.ker fB) = s₂ := by
    have h := LinearMap.finrank_range_add_finrank_ker fB
    change b_dim + Module.finrank (ZMod 2) (LinearMap.ker fB) = Module.finrank (ZMod 2) B₁ at h
    rwa [hB1_dim] at h
  have hb_le_s₂ : b_dim ≤ s₂ := by omega
  have hk_add : k_dim + b_dim = s := Submodule.finrank_quotient_add_finrank T_B
  have hb_le_s : b_dim ≤ s := by omega
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker fB) = s₂ - b_dim := by omega
  -- Choose complement V₀ of B₁ in V₂
  obtain ⟨V₀, hcompl⟩ := Submodule.exists_isCompl B₁
  have hV₀_dim : Module.finrank (ZMod 2) V₀ = d - s₂ := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    omega
  -- Coordinates on V₀ and S / T_B
  let eV : (Fin (d - s₂) → ZMod 2) ≃ₗ[ZMod 2] V₀ :=
    (Module.finBasisOfFinrankEq (ZMod 2) V₀ hV₀_dim).equivFun.symm
  let eQ : (S ⧸ T_B) ≃ₗ[ZMod 2] (Fin k_dim → ZMod 2) :=
    (Module.finBasisOfFinrankEq (ZMod 2) (S ⧸ T_B) rfl).equivFun
  let fs : Fin k_dim → (Fin (d - s₂) → ZMod 2) → ZMod 2 :=
    fun j x => eQ (T_B.mkQ (f (eV x).1)) j
  have hfs0 : ∀ j, fs j 0 = 0 := fun j => by simp [fs, hf0]
  have hfs_bilin : ∀ j x y w',
      fs j (x + y + w') - fs j (x + y) - fs j (x + w') - fs j (y + w') +
        fs j x + fs j y + fs j w' = 0 := by
    intro j x y w'
    let g := fun t => T_B.mkQ (f (eV t).1)
    have hpol_g : ∀ X Y : V2,
        (f (X + Y) - f X - f Y).1 =
          QuotientAddGroup.mk' U ((n * (n - 1) / 2) • betaW G Y.1 X.1) :=
      fun X Y => w2Map_polar 2 n hn b c e u z X Y
    have h0S : f ((eV x).1 + (eV y).1 + (eV w').1) - f ((eV x).1 + (eV y).1) -
        f ((eV x).1 + (eV w').1) - f ((eV y).1 + (eV w').1) +
        f (eV x).1 + f (eV y).1 + f (eV w').1 = 0 := by
      apply Subtype.ext
      let X := (eV x).1; let Y := (eV y).1; let W' := (eV w').1
      have h1 : (f (X + (Y + W')) - f X - f (Y + W')).1 =
          (f (X + Y) - f X - f Y).1 + (f (X + W') - f X - f W').1 := by
        rw [hpol_g, hpol_g, hpol_g, ← map_add, ← smul_add]
        congr 2
        change betaW G (Y.1 + W'.1) X.1 = betaW G Y.1 X.1 + betaW G W'.1 X.1
        rw [map_add, AddMonoidHom.add_apply]
      have h2 : f (X + Y + W') = f (X + (Y + W')) := by rw [add_assoc]
      change (f (X + Y + W')).1 - (f (X + Y)).1 - (f (X + W')).1 - (f (Y + W')).1 +
        (f X).1 + (f Y).1 + (f W').1 = 0
      simp only [AddSubgroupClass.coe_sub] at h1
      have h3 := sub_eq_zero.mpr h1
      rw [h2, ← h3]; abel
    have h0Q : g (x + y + w') - g (x + y) - g (x + w') - g (y + w') + g x + g y + g w' = 0 := by
      have h := congrArg T_B.mkQ h0S
      simp only [g, map_sub, map_add, Submodule.coe_add, map_zero] at h ⊢
      exact h
    have h0E := congrArg (fun q => eQ q j) h0Q
    simpa only [fs, g, map_sub, map_add, map_zero, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] using h0E
  have hM₀ := quad_f2_zero_count fs hfs0 hfs_bilin
  let Z0 := {x : Fin (d - s₂) → ZMod 2 // ∀ j : Fin k_dim, fs j x = 0}
  have hmem_TB : ∀ x : Z0, f (eV x.1).1 ∈ T_B := fun x => by
    rw [← Submodule.Quotient.mk_eq_zero]
    apply eQ.injective; funext j; simpa [fs] using x.2 j
  let pickY (x : Z0) : B₁ := (hmem_TB x).choose
  have hpickY (x : Z0) : f (pickY x).1 = f (eV x.1).1 := (hmem_TB x).choose_spec
  let emb : Z0 × LinearMap.ker fB →
      {X : pTorsSub 2 (VQuot G) // w2Map 2 n hn b c e u z X = 0} :=
    fun p => ⟨(eV p.1.1).1 + (pickY p.1 + p.2.1).1, by
      have hf_eq : f ((eV p.1.1).1 + (pickY p.1 + p.2.1).1) = 0 := by
        rw [hf_add_B1 _ _ (pickY p.1 + p.2.1).2, show f (pickY p.1 + p.2.1).1 = fB (pickY p.1 + p.2.1) from rfl,
          map_add, LinearMap.mem_ker.mp p.2.2, add_zero]
        change f (eV p.1.1).1 + f (pickY p.1).1 = 0
        rw [hpickY p.1, ← two_nsmul]
        exact Subtype.ext (AddMonoidHom.mem_ker.mp (f (eV p.1.1).1).2)
      exact congrArg Subtype.val hf_eq⟩
  have hemb : Function.Injective emb := by
    rintro ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ h
    have hsum : (eV x₁.1).1 + (pickY x₁ + k₁.1).1 = (eV x₂.1).1 + (pickY x₂ + k₂.1).1 :=
      congrArg Subtype.val h
    have hdiff : (eV x₁.1).1 - (eV x₂.1).1 = (pickY x₂ + k₂.1).1 - (pickY x₁ + k₁.1).1 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (pickY x₂ + k₂.1).1]; exact hsum
    have hin : (eV x₁.1).1 - (eV x₂.1).1 ∈ V₀ ⊓ B₁ :=
      ⟨V₀.sub_mem (eV x₁.1).2 (eV x₂.1).2, hdiff ▸ B₁.sub_mem (pickY x₂ + k₂.1).2 (pickY x₁ + k₁.1).2⟩
    rw [inf_comm, hcompl.inf_eq_bot, Submodule.mem_bot] at hin
    have hx : x₁ = x₂ := Subtype.ext (eV.injective (Subtype.ext (sub_eq_zero.mp hin)))
    subst hx
    have hk : k₁ = k₂ := Subtype.ext (Subtype.ext (by
      have := add_left_cancel hsum
      have := congrArg Subtype.val (add_left_cancel (show pickY x₁ + k₁.1 = pickY x₁ + k₂.1 from Subtype.ext this))
      exact this))
    exact Prod.ext rfl hk
  have hM_ge : Nat.card Z0 * 2 ^ (s₂ - b_dim) ≤
      Nat.card {X : pTorsSub 2 (VQuot G) // w2Map 2 n hn b c e u z X = 0} := by
    have h1 := Nat.card_le_card_of_injective emb hemb
    rw [Nat.card_prod, natCard_eq_pow_finrank 2 (V := LinearMap.ker fB), hker_dim] at h1
    exact h1
  -- I = 2^a with s ≤ a
  obtain ⟨a, ha_mul⟩ := natCard_eq_pow_of_isPGroup (isPGroup_quotAdd (isPGroup_WQuot_add hpG) U)
  have hI_eq : Nat.card Q = 2 ^ a := by rwa [Nat.card_congr Multiplicative.toAdd] at ha_mul
  have hs_le_a : s ≤ a := by
    have h1 : Nat.card S ≤ Nat.card Q := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [natCard_eq_pow_finrank 2, hI_eq] at h1
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h1
  rw [hI_eq]
  refine le_trans ?_ (Nat.mul_le_mul_left (2 ^ a) hM_ge)
  by_cases hcase : (d - s₂ + 1) / 2 ≤ a - b_dim
  · have h1 : 1 ≤ Nat.card Z0 := le_trans (le_max_left _ _) hM₀
    calc 2 ^ ((d + s₂ + 1) / 2)
        ≤ 2 ^ (a + (s₂ - b_dim)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 2 ^ a * (1 * 2 ^ (s₂ - b_dim)) := by rw [pow_add, one_mul]
      _ ≤ 2 ^ a * (Nat.card Z0 * 2 ^ (s₂ - b_dim)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
  · have h1 : 2 ^ (d - s₂ - 2 * k_dim) ≤ Nat.card Z0 := le_trans (le_max_right _ _) hM₀
    calc 2 ^ ((d + s₂ + 1) / 2)
        ≤ 2 ^ (a + ((d - s₂ - 2 * k_dim) + (s₂ - b_dim))) :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ = 2 ^ a * (2 ^ (d - s₂ - 2 * k_dim) * 2 ^ (s₂ - b_dim)) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ a * (Nat.card Z0 * 2 ^ (s₂ - b_dim)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)

public theorem theorem_W2 (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hclass : gamma4 G = ⊥) (_hr : 1 ≤ dRank p G hclass)
    {k : ℕ} (_hk : 1 ≤ k) (w : FreeGroup (Fin k)) (N : Normalization w)
    (hn : (p : ℤ) ∣ N.n) (_hq1 : 1 ≤ unitPairs p N) :
    ((3 ≤ p ∨ (p = 2 ∧ (4 : ℤ) ∣ N.n)) →
      (p : ℚ) ^ vRank p G * rhoG G (unitPairs p N) ≤
        (Nat.card G : ℚ) * ((idFibreCard (G := G) w : ℚ) / (Nat.card G : ℚ) ^ k)) ∧
    ((p = 2 ∧ N.n % 4 = 2) →
      (2 : ℚ) ^ ((vRank 2 G + s2Rank G + 1) / 2) * rhoG G (unitPairs 2 N) ≤
        (Nat.card G : ℚ) * ((idFibreCard (G := G) w : ℚ) / (Nat.card G : ℚ) ^ k)) := by
  constructor
  · intro hc
    have h := w2_average_bound p hpG hclass N hn (p ^ vRank p G)
      (fun u z _ => w2_IM_case1 p N.n hn N.b N.c N.e u z hc)
    simpa only [Nat.cast_pow] using h
  · rintro ⟨rfl, _⟩
    have h := w2_average_bound 2 hpG hclass N hn (2 ^ ((vRank 2 G + s2Rank G + 1) / 2))
      (fun u z _ => w2_IM_case2 hpG N.n hn N.b N.c N.e u z)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-! ### Helper for `p = 2, d = 2, s₂ = 0` in Corollary W2.1 -/

private lemma w2_IM_d2_s0 {G : Type u} [Group G] [Finite G] (hpG : IsPGroup 2 G)
    (hclass : gamma4 G = ⊥) (hr : 1 ≤ dRank 2 G hclass) (hd : vRank 2 G = 2) (hs₂ : s2Rank G = 0)
    {q nu : ℕ} (n : ℤ) (hn : (2 : ℤ) ∣ n) (b : Fin q → ℤ) (c : Fin nu → ℤ) (e : Fin q → ℤ)
    (u : Fin q → G) (z : Fin nu → G)
    (hgood : (⨆ i : {i : Fin q // ¬ (2 : ℤ) ∣ e i}, commElemSub (gamma2 G) (u i.1)) = gamma3 G) :
    4 ≤ Nat.card (Additive (WQuot G) ⧸ w2Subgroup n e u) *
      Nat.card {X : pTorsSub 2 (VQuot G) // w2Map 2 n hn b c e u z X = 0} := by
  haveI : Finite (VQuot G) := finite_VQuot G
  haveI : Finite (WQuot G) := finite_WQuot G
  haveI : Finite (Additive (WQuot G)) := finite_addWQuot G
  haveI : Finite (W1 2 G) := finite_W1 2 G
  -- First show 2 • v = 0 for all v : VQuot G from s₂ = 0
  have h2V : ∀ v : VQuot G, 2 • v = 0 := by
    let S2 : AddSubgroup (VQuot G) := pMulSub 2 (VQuot G) ⊓ pTorsSub 2 (VQuot G)
    letI : Module (ZMod 2) S2 := AddCommGroup.zmodModule fun x => Subtype.ext x.2.2
    have hS2_card : Nat.card S2 = 1 := by
      rw [natCard_eq_pow_finrank 2]; change 2 ^ s2Rank G = 1; rw [hs₂, pow_zero]
    haveI : Subsingleton S2 := (Nat.card_eq_one_iff_unique.mp hS2_card).1
    have h2zero : ∀ m : ℕ, ∀ x : VQuot G, x ∈ pMulSub 2 (VQuot G) → (2 ^ m) • x = 0 → x = 0 := by
      intro m
      induction m with
      | zero => intro x _ hx; simpa using hx
      | succ m ih =>
        intro x hx hxm
        have h2x_mem : 2 • x ∈ pMulSub 2 (VQuot G) := (pMulSub 2 (VQuot G)).nsmul_mem hx 2
        have h2x_0 : 2 • x = 0 := ih (2 • x) h2x_mem (by rwa [← mul_nsmul', ← pow_succ])
        have hmem : x ∈ S2 := ⟨hx, h2x_0⟩
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hmem⟩ : S2) 0)
    intro v
    obtain ⟨m, hm⟩ := isPGroup_VQuot hpG (2 • v)
    exact h2zero m (2 • v) ⟨v, rfl⟩ hm
  -- Hence 2 • w = 0 for all w : Additive (WQuot G)
  have h2W : ∀ w : Additive (WQuot G), 2 • w = 0 := by
    intro w
    obtain ⟨a, rfl⟩ := toW_surj w
    have ha : a.1 ∈ commSub (⊤ : Subgroup G) ⊤ := a.2
    suffices h : ∀ g : G, (hg : g ∈ gamma2 G) → 2 • toW ⟨g, hg⟩ = 0 from h a.1 a.2
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨g₁, -, g₂, -, rfl⟩
      change 2 • commW g₁ g₂ = 0
      rw [← betaW_apply, ← map_nsmul, h2V, map_zero]
    | one =>
      change 2 • toW (1 : gamma2 G) = 0
      rw [toW_one, smul_zero]
    | mul x y hx hy ihx ihy =>
      have hx2 : x ∈ gamma2 G := hx
      have hy2 : y ∈ gamma2 G := hy
      rw [show (⟨x * y, (gamma2 G).mul_mem hx2 hy2⟩ : gamma2 G) = ⟨x, hx2⟩ * ⟨y, hy2⟩ from rfl,
        toW_mul, nsmul_add, ihx, ihy, add_zero]
    | inv x hx ihx =>
      have hx2 : x ∈ gamma2 G := hx
      have : toW ⟨x⁻¹, (gamma2 G).inv_mem hx2⟩ = - toW ⟨x, hx2⟩ := by
        apply eq_neg_of_add_eq_zero_left
        rw [← toW_mul, show (⟨x⁻¹, (gamma2 G).inv_mem hx2⟩ : gamma2 G) * ⟨x, hx2⟩ = 1 from Subtype.ext (inv_mul_cancel x),
          toW_one]
      rw [this, smul_neg, ihx, neg_zero]
  -- Hence |WQuot G| = |W1 2 G| ≤ 2^(2 choose 2) = 2, and |WQuot G| ≥ 2 since r ≥ 1
  have hW_card_le : Nat.card (Additive (WQuot G)) ≤ 2 := by
    letI : Module (ZMod 2) (Additive (WQuot G)) := AddCommGroup.zmodModule h2W
    have heq : Additive (WQuot G) ≃+ W1 2 G :=
      { toFun := QuotientAddGroup.mk' (pMulSub 2 (Additive (WQuot G)))
        invFun := QuotientAddGroup.lift (pMulSub 2 (Additive (WQuot G))) (AddMonoidHom.id _)
          (by rintro _ ⟨y, rfl⟩; exact h2W y)
        left_inv := fun _ => rfl
        right_inv := fun x => Quotient.inductionOn' x fun _ => rfl
        map_add' := map_add _ }
    rw [Nat.card_congr heq.toEquiv, natCard_eq_pow_finrank 2]
    have hw := finrank_W1_le_choose_two 2 (G := G)
    rw [hd] at hw
    exact Nat.pow_le_pow_right (by omega) hw
  have hW_nontriv : ∃ w₀ : Additive (WQuot G), w₀ ≠ 0 := by
    by_contra hall; push_neg at hall
    have h23 : ∀ a ∈ gamma2 G, a ∈ gamma3 G := fun a ha => (toW_eq_zero_iff ⟨a, ha⟩).mp (hall _)
    have hbot : gamma3 G = ⊥ := by
      rw [eq_bot_iff]; intro d hd
      rw [← hclass]
      exact Subgroup.closure_mono (by
        rintro _ ⟨a, ha, g, hg, rfl⟩; exact ⟨a, h23 a ha, g, hg, rfl⟩) hd
    haveI : Subsingleton (gamma3 G) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx : x.1 = 1 := by simpa [hbot] using x.2
      have hy : y.1 = 1 := by simpa [hbot] using y.2
      rw [hx, hy]
    haveI : Subsingleton (DQuot G hclass) := inferInstanceAs (Subsingleton (gamma3 G))
    haveI : Subsingleton (D1 2 G hclass) := by
      refine ⟨fun x y => Quotient.inductionOn₂' x y fun a b => ?_⟩
      congr 1; apply Additive.toMul.injective; exact Subsingleton.elim (Additive.toMul a) (Additive.toMul b)
    have : dRank 2 G hclass = 0 := Module.finrank_zero_of_subsingleton
    omega
  -- Use goodness and r ≥ 1 to pick a unit index i₀ with toV (u i₀) ≠ 0
  have hex_i : ∃ i₀ : {i : Fin q // ¬ (2 : ℤ) ∣ e i}, toV (u i₀.1) ≠ 0 := by
    by_contra hall; push_neg at hall
    have hbot : gamma3 G = ⊥ := by
      rw [← hgood, iSup_eq_bot]; intro i
      rw [commElemSub, eq_bot_iff, Subgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      change comm a (u i.1) ∈ (⊥ : Subgroup G)
      rw [Subgroup.mem_bot]
      have hu : u i.1 ∈ gamma2 G := (toV_eq_zero_iff _).mp (hall i)
      have hc := class3_gamma2_comm hclass ha hu
      change a⁻¹ * (u i.1)⁻¹ * a * u i.1 = 1
      calc a⁻¹ * (u i.1)⁻¹ * a * u i.1 = a⁻¹ * (u i.1)⁻¹ * (a * u i.1) := by group
        _ = a⁻¹ * (u i.1)⁻¹ * (u i.1 * a) := by rw [hc]
        _ = 1 := by group
    haveI : Subsingleton (gamma3 G) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx : x.1 = 1 := by simpa [hbot] using x.2
      have hy : y.1 = 1 := by simpa [hbot] using y.2
      rw [hx, hy]
    haveI : Subsingleton (DQuot G hclass) := inferInstanceAs (Subsingleton (gamma3 G))
    haveI : Subsingleton (D1 2 G hclass) := by
      refine ⟨fun x y => Quotient.inductionOn₂' x y fun a b => ?_⟩
      congr 1; apply Additive.toMul.injective; exact Subsingleton.elim (Additive.toMul a) (Additive.toMul b)
    have : dRank 2 G hclass = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨i₀, hi₀_nz⟩ := hex_i
  -- Show betaW G (toV (u i₀)) takes a nonzero value, so w2Subgroup = ⊤
  have hex_nz : ∃ g : G, commW (u i₀.1) g ≠ 0 := by
    by_contra hall; push_neg at hall
    -- VQuot G is a 4-element 𝔽₂-vector space; pick v₂ ∉ {0, v₁}
    have hV_card : Nat.card (VQuot G) = 4 := by
      have h1 : pTorsSub 2 (VQuot G) = ⊤ := eq_top_iff.mpr fun v _ => h2V v
      have h2 := natCard_vTors_eq 2 G
      have eTop : (⊤ : AddSubgroup (VQuot G)) ≃ VQuot G :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, AddSubgroup.mem_top x⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => rfl }
      rw [hd, h1, Nat.card_congr eTop] at h2
      simpa using h2
    let v₁ := toV (u i₀.1)
    have hex_v₂ : ∃ v₂ : VQuot G, v₂ ≠ 0 ∧ v₂ ≠ v₁ := by
      classical
      by_contra hnone; push_neg at hnone
      haveI := Fintype.ofFinite (VQuot G)
      have hsub : (Finset.univ : Finset (VQuot G)) ⊆ {0, v₁} := fun v _ => by
        by_cases h0 : v = 0
        · simp [h0]
        · simp [hnone v h0]
      have hc := Finset.card_le_card hsub
      have hc2 : ({0, v₁} : Finset (VQuot G)).card ≤ 2 :=
        (Finset.card_insert_le 0 {v₁}).trans (by simp)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hV_card] at hc
      omega
    obtain ⟨v₂, hv₂_0, hv₂_1⟩ := hex_v₂
    have hv₃_ne : v₁ + v₂ ≠ 0 ∧ v₁ + v₂ ≠ v₁ ∧ v₁ + v₂ ≠ v₂ := by
      refine ⟨fun h => ?_, fun h => hv₂_0 (by simpa using h), fun h => hi₀_nz (by simpa using h)⟩
      have : v₂ = v₁ := by
        have := congrArg (v₁ + ·) h
        rw [← add_assoc, ← two_nsmul, h2V, zero_add, add_zero] at this
        exact this
      exact hv₂_1 this
    have hV_cases : ∀ v : VQuot G, v = 0 ∨ v = v₁ ∨ v = v₂ ∨ v = v₁ + v₂ := by
      classical
      intro v
      let S : Finset (VQuot G) := {0, v₁, v₂, v₁ + v₂}
      have hScard : S.card = 4 := by
        dsimp only [S]
        have hv1_ne0 : v₁ ≠ 0 := hi₀_nz
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hv₃_ne.2.2.symm]
        · simp [hv₂_1.symm, hv₃_ne.2.1.symm]
        · simp [hv1_ne0.symm, hv₂_0.symm, hv₃_ne.1.symm]
      haveI := Fintype.ofFinite (VQuot G)
      have hSuniv : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by
        rw [hScard, Finset.card_univ, ← Nat.card_eq_fintype_card, hV_card])
      have hvS : v ∈ S := hSuniv ▸ Finset.mem_univ v
      simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hvS
    have hb_self : ∀ v : VQuot G, betaW G v v = 0 := fun v => by
      obtain ⟨g, rfl⟩ := toV_surj v; rw [betaW_apply, commW_self]
    have hb_v1 : ∀ v : VQuot G, betaW G v₁ v = 0 := fun v => by
      obtain ⟨g, rfl⟩ := toV_surj v; rw [show v₁ = toV (u i₀.1) from rfl, betaW_apply, hall g]
    have hb_sym : ∀ x y : VQuot G, betaW G y x = betaW G x y := fun x y => by
      have h := hb_self (x + y)
      simp only [map_add, AddMonoidHom.add_apply, hb_self, zero_add, add_zero] at h
      have h2 := congrArg (· + betaW G x y) h
      rw [add_assoc, ← two_nsmul, h2W, add_zero, zero_add] at h2
      exact h2
    have hb_all : ∀ x y : VQuot G, betaW G x y = 0 := by
      intro x y
      rcases hV_cases x with rfl | rfl | rfl | rfl <;>
        rcases hV_cases y with rfl | rfl | rfl | rfl <;>
        simp [hb_self, hb_v1, hb_sym v₁, map_add, map_zero,
          AddMonoidHom.add_apply, AddMonoidHom.zero_apply]
    -- Contradicts hW_nontriv
    obtain ⟨w₀, hw₀⟩ := hW_nontriv
    obtain ⟨a, rfl⟩ := toW_surj w₀
    apply hw₀
    suffices h : ∀ g : G, (hg : g ∈ gamma2 G) → toW ⟨g, hg⟩ = 0 from h a.1 a.2
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨g₁, -, g₂, -, rfl⟩
      change commW g₁ g₂ = 0; rw [← betaW_apply, hb_all]
    | one => exact toW_one
    | mul x y hx hy ihx ihy =>
      have hx2 : x ∈ gamma2 G := hx
      have hy2 : y ∈ gamma2 G := hy
      rw [show (⟨x * y, (gamma2 G).mul_mem hx2 hy2⟩ : gamma2 G) = ⟨x, hx2⟩ * ⟨y, hy2⟩ from rfl,
        toW_mul, ihx, ihy, add_zero]
    | inv x hx ihx =>
      have hx2 : x ∈ gamma2 G := hx
      apply eq_of_sub_eq_zero; rw [sub_zero]
      have h0 : toW ⟨x⁻¹, (gamma2 G).inv_mem hx2⟩ + toW ⟨x, hx2⟩ = 0 := by
        rw [← toW_mul, show (⟨x⁻¹, (gamma2 G).inv_mem hx2⟩ : gamma2 G) * ⟨x, hx2⟩ = 1 from Subtype.ext (inv_mul_cancel x),
          toW_one]
      rwa [ihx, add_zero] at h0
  obtain ⟨g₀, hg₀⟩ := hex_nz
  have he_comm : e i₀.1 • commW (u i₀.1) g₀ = commW (u i₀.1) g₀ := by
    have hodd : e i₀.1 % 2 = 1 := by
      have h := i₀.2; omega
    have hdiv : e i₀.1 = 2 * (e i₀.1 / 2) + 1 := by omega
    have h2z : ∀ w : Additive (WQuot G), (2 : ℤ) • w = 0 := fun w => by
      simpa [two_zsmul, two_nsmul] using h2W w
    rw [hdiv, add_zsmul, one_zsmul, mul_zsmul, h2z, zero_add]
  have hmemU : commW (u i₀.1) g₀ ∈ w2Subgroup n e u := by
    rw [← he_comm]
    exact AddSubgroup.mem_sup_right (AddSubgroup.mem_iSup_of_mem i₀.1 ⟨g₀, rfl⟩)
  have hU_top : w2Subgroup n e u = ⊤ := by
    classical
    rw [eq_top_iff]; intro w _
    haveI := Fintype.ofFinite (Additive (WQuot G))
    let S : Finset (Additive (WQuot G)) := {0, commW (u i₀.1) g₀}
    have hScard : S.card = 2 := Finset.card_pair hg₀.symm
    have hSuniv : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by
      rw [hScard, Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
    have hwS : w ∈ S := hSuniv ▸ Finset.mem_univ w
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hwS
    rcases hwS with rfl | rfl
    · exact (w2Subgroup n e u).zero_mem
    · exact hmemU
  have hI_ge : 1 ≤ Nat.card (Additive (WQuot G) ⧸ w2Subgroup n e u) := natCard_pos_of_nonempty
  have hall0 : ∀ X : pTorsSub 2 (VQuot G), w2Map 2 n hn b c e u z X = 0 := fun X => by
    obtain ⟨w', hw'⟩ := QuotientAddGroup.mk'_surjective (w2Subgroup n e u) (w2Map 2 n hn b c e u z X)
    rw [← hw']
    change QuotientAddGroup.mk w' = 0
    rw [QuotientAddGroup.eq_zero_iff, hU_top]
    exact AddSubgroup.mem_top _
  have hM_eq : Nat.card {X : pTorsSub 2 (VQuot G) // w2Map 2 n hn b c e u z X = 0} = 4 := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall0), natCard_vTors_eq 2 G, hd]; norm_num
  rw [hM_eq]; omega

/-! ### Companion Paper Theorem 3 (internal T2 / Corollary W2.1) and Theorem 2 (internal T1 / Corollary W3.1) -/

private lemma idFibre_of_W2_ge_one {G : Type u} [Group G] [Finite G] {k : ℕ} (hk : 1 ≤ k)
    {w : FreeGroup (Fin k)}
    (h : (1 : ℚ) ≤ (Nat.card G : ℚ) * ((idFibreCard (G := G) w : ℚ) / (Nat.card G : ℚ) ^ k)) :
    Nat.card G ^ (k - 1) ≤ idFibreCard (G := G) w := by
  have hGpos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr natCard_pos_of_nonempty
  have hk_eq : (Nat.card G : ℚ) ^ k = (Nat.card G : ℚ) * (Nat.card G : ℚ) ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hk_eq] at h
  have h1 : (Nat.card G : ℚ) ^ (k - 1) ≤ (idFibreCard (G := G) w : ℚ) := by
    have h2 : (Nat.card G : ℚ) * ((idFibreCard (G := G) w : ℚ) /
        ((Nat.card G : ℚ) * (Nat.card G : ℚ) ^ (k - 1))) =
        (idFibreCard (G := G) w : ℚ) / (Nat.card G : ℚ) ^ (k - 1) := by
      field_simp [ne_of_gt hGpos]
    rw [h2] at h
    exact (le_div_iff₀ (pow_pos hGpos _)).mp h |> fun h' => by simpa using h'
  exact_mod_cast h1

public theorem theorem_T2_cor_W2_1 (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hclass : gamma4 G = ⊥) (hr : 1 ≤ dRank p G hclass)
    {k : ℕ} (hk : 1 ≤ k) (w : FreeGroup (Fin k))
    (hN : ∃ N : Normalization w, dRank p G hclass ≤ unitPairs p N) :
    (Nat.card G) ^ (k - 1) ≤ idFibreCard (G := G) w := by
  have hp : Fact p.Prime := inferInstance
  obtain ⟨N, hq1⟩ := hN
  by_cases hn : (p : ℤ) ∣ N.n
  · haveI : Finite (VQuot G) := finite_VQuot G
    haveI : Finite (V1 p G) := finite_V1 p G
    haveI : Finite (WQuot G) := finite_WQuot G
    haveI : Finite (W1 p G) := finite_W1 p G
    haveI : Finite (D1 p G hclass) := finite_D1 p G hclass
    haveI : Module.Finite (ZMod p) (W1 p G) := Module.Finite.of_finite
    refine idFibre_of_W2_ge_one hk ?_
    have hspan := gamma1Map_spanning p hclass
    have hrho_eq := rhoG_eq_rho_gamma1 p hpG hclass (unitPairs p N)
    have hq1_pos : 1 ≤ unitPairs p N := le_trans hr hq1
    have hw2 := theorem_W2 p hpG hclass hr hk w N hn hq1_pos
    have hd2 : 2 ≤ vRank p G := vRank_ge_two_of_dRank_pos p hclass hr
    by_cases hp2 : p = 2
    · subst hp2
      by_cases h4 : (4 : ℤ) ∣ N.n
      · have h1 := hw2.1 (Or.inr ⟨rfl, h4⟩)
        rcases (corollary_W1_1 2 (gamma1Map 2 G hclass) hspan hr hq1).1 rfl with ⟨h11a, h11b, h11c⟩
        rw [hrho_eq] at h1
        have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ vRank 2 G := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd2
        nlinarith
      · have hmod : N.n % 4 = 2 := by rcases hn with ⟨m, hm⟩; rw [hm] at h4 ⊢; omega
        have h2 := hw2.2 ⟨rfl, hmod⟩
        rw [hrho_eq] at h2
        by_cases hr1 : dRank 2 G hclass = 1
        · have hw1 := (theorem_W1 2 (gamma1Map 2 G hclass) hspan 1).2.1
          have hw1' := (theorem_W1 2 (gamma1Map 2 G hclass) hspan 1).1
          have hP : P_prob 2 1 1 = 1 / 2 := by simp [P_prob]; norm_num
          have hrho1 : (1 : ℚ) / 2 ≤ rho 2 (gamma1Map 2 G hclass) 1 := by
            have := le_trans hw1' hw1; rwa [show Module.finrank (ZMod 2) (D1 2 G hclass) = 1 from hr1, hP] at this
          have hmono := rho_mono_t 2 (gamma1Map 2 G hclass) (by omega : 1 ≤ unitPairs 2 N)
          have hpow : (2 : ℚ) ≤ (2 : ℚ) ^ ((vRank 2 G + s2Rank G + 1) / 2) := by
            exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ (vRank 2 G + s2Rank G + 1) / 2)
          nlinarith
        · by_cases hd3 : 3 ≤ vRank 2 G
          · rcases (corollary_W1_1 2 (gamma1Map 2 G hclass) hspan hr hq1).1 rfl with ⟨h11a, h11b, h11c⟩
            have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ ((vRank 2 G + s2Rank G + 1) / 2) := by
              exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ (vRank 2 G + s2Rank G + 1) / 2)
            nlinarith
          · have hd_eq : vRank 2 G = 2 := by omega
            have hr2 : dRank 2 G hclass = 2 := by
              have hw1_le := finrank_W1_le_choose_two 2 (G := G)
              rw [hd_eq] at hw1_le
              have hwe : wEff 2 (gamma1Map 2 G hclass) ≤ 1 := by
                have := Submodule.finrank_quotient_le (commonKer (gamma1Map 2 G hclass))
                exact le_trans this hw1_le
              have hw02 := theorem_W0_2 2 hpG hclass hr
              have hd_le2 : dRank 2 G hclass ≤ 2 := by nlinarith [hw02.1, hw02.2.1]
              omega
            have hrho_ge : (3 : ℚ) / 8 ≤ rho 2 (gamma1Map 2 G hclass) (unitPairs 2 N) := by
              have hw1 := le_trans (theorem_W1 2 (gamma1Map 2 G hclass) hspan 2).1
                (theorem_W1 2 (gamma1Map 2 G hclass) hspan 2).2.1
              have hP : P_prob 2 2 2 = 3 / 8 := by simp [P_prob, Finset.prod_range_succ]; norm_num
              rw [show Module.finrank (ZMod 2) (D1 2 G hclass) = 2 from hr2, hP] at hw1
              exact le_trans hw1 (rho_mono_t 2 (gamma1Map 2 G hclass) (by omega))
            by_cases hs0 : s2Rank G = 0
            · have havg := w2_average_bound 2 hpG hclass N hn 4
                (fun u z hg => w2_IM_d2_s0 hpG hclass hr hd_eq hs0 N.n hn N.b N.c N.e u z hg)
              rw [hrho_eq] at havg
              nlinarith
            · have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ ((vRank 2 G + s2Rank G + 1) / 2) := by
                exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ (vRank 2 G + s2Rank G + 1) / 2)
              nlinarith
    · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      have h1 := hw2.1 (Or.inl hp3)
      rcases (corollary_W1_1 p (gamma1Map p G hclass) hspan hr hq1).2 hp3 with
        ⟨h11a, h11b, h11c, h11d, h11e, h11f⟩
      rw [hrho_eq] at h1
      have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.out.pos
      have hpow : (p : ℚ) ≤ (p : ℚ) ^ vRank p G := by
        have h1 : p ≤ p ^ vRank p G := by
          simpa using Nat.pow_le_pow_right hp.out.pos (by omega : 1 ≤ vRank p G)
        exact_mod_cast h1
      have hprho : (1 : ℚ) ≤ (p : ℚ) * rho p (gamma1Map p G hclass) (unitPairs p N) := by
        have hlt : (1 : ℚ) / (p : ℚ) < rho p (gamma1Map p G hclass) (unitPairs p N) := by linarith
        have := (div_lt_iff₀ hp_pos).mp hlt
        linarith
      nlinarith
  · exact idFibre_ge_of_not_dvd p hpG hclass N hn

public theorem theorem_T1_cor_W3_1 (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hclass : gamma4 G = ⊥) (hr : 3 ≤ dRank p G hclass)
    {k : ℕ} (hk : 1 ≤ k) (w : FreeGroup (Fin k))
    (hN : ∃ N : Normalization w, dRank p G hclass - 1 ≤ unitPairs p N) :
    (Nat.card G) ^ (k - 1) ≤ idFibreCard (G := G) w := by
  have hp : Fact p.Prime := inferInstance
  obtain ⟨N, hq1⟩ := hN
  by_cases hn : (p : ℤ) ∣ N.n
  · haveI : Finite (VQuot G) := finite_VQuot G
    haveI : Finite (V1 p G) := finite_V1 p G
    haveI : Finite (WQuot G) := finite_WQuot G
    haveI : Finite (W1 p G) := finite_W1 p G
    haveI : Finite (D1 p G hclass) := finite_D1 p G hclass
    haveI : Module.Finite (ZMod p) (W1 p G) := Module.Finite.of_finite
    refine idFibre_of_W2_ge_one hk ?_
    have hspan := gamma1Map_spanning p hclass
    have hrho_eq := rhoG_eq_rho_gamma1 p hpG hclass (unitPairs p N)
    have hw03 := corollary_W0_3 p hpG hclass hr
    have hwe : 2 ≤ wEff p (gamma1Map p G hclass) := hw03.1
    have hd3 : 3 ≤ vRank p G := hw03.2.2.1
    have hr1 : 1 ≤ dRank p G hclass := by omega
    have hq1_pos : 1 ≤ unitPairs p N := by omega
    have hw2 := theorem_W2 p hpG hclass hr1 hk w N hn hq1_pos
    have hr_fin : 2 ≤ Module.finrank (ZMod p) (D1 p G hclass) := by
      change 2 ≤ dRank p G hclass; omega
    have hrho_ge : Q_prob p (dRank p G hclass) (dRank p G hclass - 1) ≤
        rho p (gamma1Map p G hclass) (unitPairs p N) := by
      refine le_trans (theorem_W3 p (gamma1Map p G hclass) hspan hr_fin hwe (by omega))
        (rho_mono_t p (gamma1Map p G hclass) hq1)
    by_cases hp2 : p = 2
    · subst hp2
      have hQ_ge : (1 : ℚ) / 4 ≤ Q_prob 2 (dRank 2 G hclass) (dRank 2 G hclass - 1) := by
        unfold Q_prob
        by_cases hr3 : dRank 2 G hclass = 3
        · rw [hr3]; simp [P_prob, Finset.prod_range_succ]; norm_num
        · have hr4 : 4 ≤ dRank 2 G hclass := by omega
          have hP := P_prob_two_lower (r := dRank 2 G hclass - 1) (by omega)
          have hpow : (8 : ℚ) ≤ (2 : ℚ) ^ (dRank 2 G hclass - 1) := by
            exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ dRank 2 G hclass - 1)
          have hinv : ((2 : ℚ) ^ (dRank 2 G hclass - 1))⁻¹ ≤ 1 / 8 := by
            rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]; exact hpow
          nlinarith
      by_cases h4 : (4 : ℤ) ∣ N.n
      · have h1 := hw2.1 (Or.inr ⟨rfl, h4⟩); rw [hrho_eq] at h1
        have hpow : (8 : ℚ) ≤ (2 : ℚ) ^ vRank 2 G := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd3
        nlinarith
      · have hmod : N.n % 4 = 2 := by rcases hn with ⟨m, hm⟩; rw [hm] at h4 ⊢; omega
        have h2 := hw2.2 ⟨rfl, hmod⟩; rw [hrho_eq] at h2
        have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ ((vRank 2 G + s2Rank G + 1) / 2) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ (vRank 2 G + s2Rank G + 1) / 2)
        nlinarith
    · have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      have h1 := hw2.1 (Or.inl hp3); rw [hrho_eq] at h1
      have hP := P_prob_odd_lower hp3 (r := dRank p G hclass - 1) (by omega)
      have hP59 : (5 : ℚ) / 9 < P_prob p (dRank p G hclass - 1) (dRank p G hclass - 1) := by
        have h3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
        have h5 : (5 : ℚ) / 9 ≤ ((p : ℚ) ^ 2 - p - 1) / (p : ℚ) ^ 2 := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        linarith
      have hpow_f : (9 : ℚ) ≤ (p : ℚ) ^ (dRank p G hclass - 1) := by
        calc (9 : ℚ) = 3 ^ 2 := by norm_num
          _ ≤ (p : ℚ) ^ 2 := by nlinarith [show (3 : ℚ) ≤ p by exact_mod_cast hp3]
          _ ≤ (p : ℚ) ^ (dRank p G hclass - 1) := by
              exact_mod_cast Nat.pow_le_pow_right hp.out.pos (by omega : 2 ≤ dRank p G hclass - 1)
      have hinv : ((p : ℚ) ^ (dRank p G hclass - 1))⁻¹ ≤ 1 / 9 := by
        rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]; exact hpow_f
      have hQ : (40 : ℚ) / 81 ≤ Q_prob p (dRank p G hclass) (dRank p G hclass - 1) := by
        unfold Q_prob; nlinarith
      have hpow_d : (27 : ℚ) ≤ (p : ℚ) ^ vRank p G := by
        calc (27 : ℚ) = 3 ^ 3 := by norm_num
          _ ≤ (p : ℚ) ^ 3 := by nlinarith [show (3 : ℚ) ≤ p by exact_mod_cast hp3]
          _ ≤ (p : ℚ) ^ vRank p G := by
              exact_mod_cast Nat.pow_le_pow_right hp.out.pos hd3
      nlinarith
  · exact idFibre_ge_of_not_dvd p hpG hclass N hn

end AmitWallAMultiletter
