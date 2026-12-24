/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmitWallAMultiletter.Defs
public import AmitWallAMultiletter.N0
import AmitWallAMultiletter.W1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma W0.1, Theorem W0.2, and Corollary W0.3: Jacobi Rank and Multi-Letter Span Bounds

`lemma_W0_1` is for linear maps with spanning image between finite `𝔽_p`-spaces and `r ≥ 1`
(its second part for `r ≥ 2` and `w_eff ≥ 2`). `theorem_W0_2` (`r ≥ 1`) and `corollary_W0_3`
(`r ≥ 3`) are for finite `p`-groups of class at most 3.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

namespace AmitWallAMultiletter

universe u v w

/-! ### Helper Lemmas on `maxRank`, `rho`, `tMin`, and `Submodule` Ranks -/

public lemma finrank_range_le_maxRank (p : ℕ) [Fact p.Prime] {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁] [Finite D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (v : V₁) :
    Module.finrank (ZMod p) (LinearMap.range (Γ v)) ≤ maxRank p Γ := by
  haveI : Module.Finite (ZMod p) D₁ := Module.Finite.of_finite
  apply le_csSup
  · refine ⟨Module.finrank (ZMod p) D₁, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact Submodule.finrank_le _
  · exact ⟨v, rfl⟩

public lemma exists_maxRank_attained (p : ℕ) [Fact p.Prime] {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁] [Finite D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) :
    ∃ v : V₁, Module.finrank (ZMod p) (LinearMap.range (Γ v)) = maxRank p Γ := by
  haveI : Module.Finite (ZMod p) D₁ := Module.Finite.of_finite
  exact Nat.sSup_mem (s := {m : ℕ | ∃ v : V₁, Module.finrank (ZMod p) (LinearMap.range (Γ v)) = m})
    ⟨0, 0, by simp⟩
    ⟨Module.finrank (ZMod p) D₁, by rintro _ ⟨u, rfl⟩; exact Submodule.finrank_le _⟩

public lemma finrank_iSup_le_sum (p : ℕ) [Fact p.Prime] {D₁ : Type*}
    [AddCommGroup D₁] [Module (ZMod p) D₁] [Finite D₁]
    {ι : Type*} [Fintype ι] (S : ι → Submodule (ZMod p) D₁) :
    Module.finrank (ZMod p) (⨆ i : ι, S i : Submodule (ZMod p) D₁) ≤
      ∑ i : ι, Module.finrank (ZMod p) (S i) := by
  haveI : Module.Finite (ZMod p) D₁ := Module.Finite.of_finite
  classical
  have h : ∀ s : Finset ι,
      Module.finrank (ZMod p) (⨆ i ∈ s, S i : Submodule (ZMod p) D₁) ≤
        ∑ i ∈ s, Module.finrank (ZMod p) (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ s, S i)
      omega
  have hu : (⨆ i ∈ (Finset.univ : Finset ι), S i) = ⨆ i, S i :=
    le_antisymm (iSup₂_le fun i _ => le_iSup S i)
      (iSup_le fun i => le_iSup₂_of_le i (Finset.mem_univ i) le_rfl)
  rw [← hu]
  exact h Finset.univ

public lemma rho_pos_iff_exists (p : ℕ) {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (t : ℕ) :
    0 < rho p Γ t ↔ ∃ u : Fin t → V₁, (⨆ i : Fin t, LinearMap.range (Γ (u i))) = ⊤ := by
  unfold rho
  have hden : (0 : ℚ) < (Nat.card (Fin t → V₁) : ℚ) :=
    Nat.cast_pos.mpr natCard_pos_of_nonempty
  rw [div_pos_iff_of_pos_right hden, Nat.cast_pos]
  classical
  haveI := Fintype.ofFinite V₁
  rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
  exact ⟨fun ⟨u⟩ => ⟨u.1, u.2⟩, fun ⟨u, hu⟩ => ⟨⟨u, hu⟩⟩⟩

public lemma finite_VQuot (G : Type u) [Group G] [Finite G] : Finite (VQuot G) := by
  haveI : Finite (Abelianization G) := Quotient.finite _
  exact Finite.of_equiv _ Additive.ofMul

public lemma finite_V1 (p : ℕ) (G : Type u) [Group G] [Finite G] : Finite (V1 p G) := by
  haveI := finite_VQuot G
  exact Quotient.finite _

public lemma finite_WQuot (G : Type u) [Group G] [Finite G] : Finite (WQuot G) :=
  Quotient.finite _

public lemma finite_addWQuot (G : Type u) [Group G] [Finite G] : Finite (Additive (WQuot G)) := by
  haveI := finite_WQuot G
  exact Finite.of_equiv _ Additive.ofMul

public lemma finite_W1 (p : ℕ) (G : Type u) [Group G] [Finite G] : Finite (W1 p G) := by
  haveI := finite_addWQuot G
  exact Quotient.finite _

public lemma finite_D1 (p : ℕ) (G : Type u) [Group G] [Finite G] (hclass : gamma4 G = ⊥) :
    Finite (D1 p G hclass) := by
  haveI : Finite (DQuot G hclass) := inferInstanceAs (Finite (gamma3 G))
  haveI : Finite (Additive (DQuot G hclass)) := Finite.of_equiv _ Additive.ofMul
  exact Quotient.finite _

private lemma iSup_fin_succ {α : Type*} [CompleteLattice α] {n : ℕ} (f : Fin (n + 1) → α) :
    (⨆ i : Fin (n + 1), f i) = f 0 ⊔ ⨆ j : Fin n, f j.succ := by
  apply le_antisymm
  · refine iSup_le fun i =>
      Fin.cases le_sup_left (fun j => le_sup_of_le_right (le_iSup (fun j => f j.succ) j)) i
  · exact sup_le (le_iSup f 0) (iSup_le fun j => le_iSup f j.succ)

private lemma greedy_span_extend (p : ℕ) [Fact p.Prime] {V₁ W₁ D₁ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁] [Finite D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁)) (hspan : HasSpanningImage Γ) :
    ∀ (d : ℕ) (U : Submodule (ZMod p) D₁),
      Module.finrank (ZMod p) D₁ - Module.finrank (ZMod p) U = d →
      ∃ u : Fin d → V₁, U ⊔ (⨆ i : Fin d, LinearMap.range (Γ (u i))) = ⊤ := by
  haveI : Module.Finite (ZMod p) D₁ := Module.Finite.of_finite
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | d
    · intro U hU
      have hle : Module.finrank (ZMod p) U ≤ Module.finrank (ZMod p) D₁ := Submodule.finrank_le U
      have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      exact ⟨Fin.elim0, by simp [htop]⟩
    · intro U hU
      have hne : U ≠ ⊤ := fun h => by rw [h, finrank_top] at hU; omega
      have hex : ∃ v : V₁, ¬ LinearMap.range (Γ v) ≤ U := by
        by_contra ha; push_neg at ha
        apply hne; rw [eq_top_iff, ← hspan]; exact iSup_le ha
      obtain ⟨v, hv⟩ := hex
      have hlt : U < U ⊔ LinearMap.range (Γ v) := lt_of_le_of_ne le_sup_left fun heq =>
        hv (le_trans le_sup_right (le_of_eq heq.symm))
      have hdim_lt : Module.finrank (ZMod p) U < Module.finrank (ZMod p) (U ⊔ LinearMap.range (Γ v) : Submodule _ _) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hdim_le := Submodule.finrank_le (U ⊔ LinearMap.range (Γ v) : Submodule _ _)
      set d' := Module.finrank (ZMod p) D₁ - Module.finrank (ZMod p) (U ⊔ LinearMap.range (Γ v) : Submodule _ _)
      have hd' : d' ≤ d := by omega
      obtain ⟨u, hu⟩ := ih d' (by omega) (U ⊔ LinearMap.range (Γ v)) rfl
      let u' : Fin (d + 1) → V₁ := Fin.cons (α := fun _ => V₁) v fun i =>
        if h : i.val < d' then u ⟨i.val, h⟩ else 0
      refine ⟨u', ?_⟩
      rw [iSup_fin_succ]
      simp only [u', Fin.cons_zero, Fin.cons_succ]
      rw [← sup_assoc, eq_top_iff, ← hu]
      refine sup_le le_sup_left (iSup_le fun j => le_trans ?_ le_sup_right)
      have : u j = (if h : j.val < d' then u ⟨j.val, h⟩ else 0) := by simp [j.isLt]
      rw [this]
      exact le_iSup (fun i : Fin d => LinearMap.range (Γ (if h : i.val < d' then u ⟨i.val, h⟩ else 0)))
        ⟨j.val, by omega⟩

/-! ### Lemma W0.1 -/

public theorem lemma_W0_1 (p : ℕ) [Fact p.Prime] {V₁ : Type u} {W₁ : Type v} {D₁ : Type w}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [Finite V₁]
    [AddCommGroup W₁] [Module (ZMod p) W₁] [Finite W₁]
    [AddCommGroup D₁] [Module (ZMod p) D₁] [Finite D₁]
    (Γ : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] D₁))
    (hspan : HasSpanningImage Γ) (hr : 1 ≤ Module.finrank (ZMod p) D₁) :
    (1 ≤ tMin p Γ ∧ 0 < rho p Γ (tMin p Γ) ∧
      Module.finrank (ZMod p) D₁ ≤ tMin p Γ * maxRank p Γ ∧
      tMin p Γ ≤ Module.finrank (ZMod p) D₁ - maxRank p Γ + 1) ∧
    (2 ≤ Module.finrank (ZMod p) D₁ → 2 ≤ wEff p Γ →
      2 ≤ maxRank p Γ ∧ tMin p Γ ≤ Module.finrank (ZMod p) D₁ - 1) := by
  haveI : Module.Finite (ZMod p) D₁ := Module.Finite.of_finite
  haveI : Module.Finite (ZMod p) W₁ := Module.Finite.of_finite
  set r := Module.finrank (ZMod p) D₁
  obtain ⟨v₀, hv₀⟩ := exists_maxRank_attained p Γ
  obtain ⟨uext, huext⟩ := greedy_span_extend p Γ hspan (r - maxRank p Γ) (LinearMap.range (Γ v₀))
    (by rw [hv₀])
  have hex_wit : ∃ u : Fin (r - maxRank p Γ + 1) → V₁,
      (⨆ i, LinearMap.range (Γ (u i))) = ⊤ :=
    ⟨Fin.cons (α := fun _ => V₁) v₀ uext, by rw [iSup_fin_succ]; simpa using huext⟩
  have hS_mem : r - maxRank p Γ + 1 ∈ {t : ℕ | 1 ≤ t ∧ 0 < rho p Γ t} :=
    ⟨by omega, (rho_pos_iff_exists p Γ _).mpr hex_wit⟩
  have ht_spec := Nat.sInf_mem (⟨_, hS_mem⟩ : {t : ℕ | 1 ≤ t ∧ 0 < rho p Γ t}.Nonempty)
  have ht_le : tMin p Γ ≤ r - maxRank p Γ + 1 := Nat.sInf_le hS_mem
  have hr_le : r ≤ tMin p Γ * maxRank p Γ := by
    obtain ⟨u, hu⟩ := (rho_pos_iff_exists p Γ (tMin p Γ)).mp ht_spec.2
    have h1 := finrank_iSup_le_sum p (fun i => LinearMap.range (Γ (u i)))
    rw [hu, finrank_top] at h1
    have h2 : ∑ i : Fin (tMin p Γ), Module.finrank (ZMod p) (LinearMap.range (Γ (u i))) ≤
        ∑ _i : Fin (tMin p Γ), maxRank p Γ :=
      Finset.sum_le_sum fun i _ => finrank_range_le_maxRank p Γ (u i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    exact le_trans h1 h2
  refine ⟨⟨ht_spec.1, ht_spec.2, hr_le, ht_le⟩, fun hr2 hweff2 => ?_⟩
  have hm2 : 2 ≤ maxRank p Γ := by
    by_contra hm_lt
    have hm_le1 : ∀ v : V₁, Module.finrank (ZMod p) (LinearMap.range (Γ v)) ≤ 1 :=
      fun v => le_trans (finrank_range_le_maxRank p Γ v) (by omega)
    have hrank1_factor : ∀ v : V₁, Γ v ≠ 0 →
        ∃ (d : D₁) (α : W₁ →ₗ[ZMod p] ZMod p), d ≠ 0 ∧ α ≠ 0 ∧ Γ v = α.smulRight d := by
      intro v hv
      have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range (Γ v)) := by
        apply Module.finrank_pos_iff.mpr
        obtain ⟨w, hw⟩ : ∃ w, Γ v w ≠ 0 := by
          by_contra ha; push_neg at ha; exact hv (LinearMap.ext ha)
        exact ⟨0, ⟨Γ v w, ⟨w, rfl⟩⟩, fun h => hw (congrArg Subtype.val h).symm⟩
      have h1 : Module.finrank (ZMod p) (LinearMap.range (Γ v)) = 1 := by
        have := hm_le1 v; omega
      haveI := Module.finrank_pos_iff.mp hpos
      obtain ⟨y, hy⟩ := exists_ne (0 : LinearMap.range (Γ v))
      have hd : y.1 ≠ 0 := fun h => hy (Subtype.ext h)
      have hspan_y : Submodule.span (ZMod p) {y} = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hy, h1])
      have hex_c : ∀ w : W₁, ∃! c : ZMod p, c • y.1 = Γ v w := by
        intro w
        have hmem_w : (⟨Γ v w, ⟨w, rfl⟩⟩ : LinearMap.range (Γ v)) ∈ Submodule.span (ZMod p) {y} := by
          rw [hspan_y]; exact Submodule.mem_top
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_w
        have hc1 : c • y.1 = Γ v w := congrArg Subtype.val hc
        refine ⟨c, hc1, fun c' hc' => ?_⟩
        have hsub : (c' - c) • y.1 = 0 := by rw [sub_smul, hc', hc1, sub_self]
        rcases smul_eq_zero.mp hsub with h0 | h0
        · exact sub_eq_zero.mp h0
        · exact absurd h0 hd
      let α : W₁ →ₗ[ZMod p] ZMod p :=
        { toFun := fun w => (hex_c w).choose
          map_add' := fun w₁ w₂ => by
            apply (hex_c (w₁ + w₂)).unique (hex_c (w₁ + w₂)).choose_spec.1
            rw [add_smul, (hex_c w₁).choose_spec.1, (hex_c w₂).choose_spec.1, map_add]
          map_smul' := fun s w => by
            apply (hex_c (s • w)).unique (hex_c (s • w)).choose_spec.1
            rw [RingHom.id_apply, smul_assoc, (hex_c w).choose_spec.1, map_smul] }
      have hα_nz : α ≠ 0 := by
        intro h0; apply hv; ext w
        have := (hex_c w).choose_spec.1
        change α w • y.1 = Γ v w at this
        simp [h0] at this; exact this.symm
      exact ⟨y.1, α, hd, hα_nz, LinearMap.ext fun w => ((hex_c w).choose_spec.1).symm⟩
    have hsum_indep : ∀ (d₁ d₂ : D₁) (α₁ α₂ : W₁ →ₗ[ZMod p] ZMod p),
        (∀ c : ZMod p, d₂ ≠ c • d₁) → d₁ ≠ 0 →
        (∀ c : ZMod p, α₂ ≠ c • α₁) → α₁ ≠ 0 →
        2 ≤ Module.finrank (ZMod p) (LinearMap.range (α₁.smulRight d₁ + α₂.smulRight d₂)) := by
      intro d₁ d₂ α₁ α₂ hd_ind hd₁ hα_ind hα₁
      have hker_ne : ¬ LinearMap.ker α₁ ≤ LinearMap.ker α₂ := by
        intro hle
        obtain ⟨w₁, hw₁⟩ : ∃ w₁, α₁ w₁ ≠ 0 := by
          by_contra ha; push_neg at ha; exact hα₁ (LinearMap.ext ha)
        apply hα_ind (α₂ w₁ * (α₁ w₁)⁻¹)
        ext w
        have hmem : w - (α₁ w * (α₁ w₁)⁻¹) • w₁ ∈ LinearMap.ker α₁ := by
          simp [LinearMap.mem_ker]; field_simp; ring
        have h2 := LinearMap.mem_ker.mp (hle hmem)
        simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
        rw [LinearMap.smul_apply, smul_eq_mul, h2]; ring
      have hker_ne2 : ¬ LinearMap.ker α₂ ≤ LinearMap.ker α₁ := by
        intro hle
        obtain ⟨w₂, hw₂⟩ : ∃ w₂, α₂ w₂ ≠ 0 := by
          by_contra ha; push_neg at ha
          exact hα_ind 0 (by rw [zero_smul]; exact LinearMap.ext ha)
        have hc : ∃ c : ZMod p, α₁ = c • α₂ := by
          refine ⟨α₁ w₂ * (α₂ w₂)⁻¹, LinearMap.ext fun w => ?_⟩
          have hmem : w - (α₂ w * (α₂ w₂)⁻¹) • w₂ ∈ LinearMap.ker α₂ := by
            simp [LinearMap.mem_ker]; field_simp; ring
          have h1 := LinearMap.mem_ker.mp (hle hmem)
          simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
          rw [LinearMap.smul_apply, smul_eq_mul, h1]; ring
        obtain ⟨c, rfl⟩ := hc
        have hc0 : c ≠ 0 := fun h => hα₁ (by simp [h])
        exact hα_ind c⁻¹ (by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul])
      obtain ⟨w₂, hw₂k, hw₂nz⟩ : ∃ w₂, α₁ w₂ = 0 ∧ α₂ w₂ ≠ 0 := by
        rw [SetLike.not_le_iff_exists] at hker_ne
        obtain ⟨w, hw1, hw2⟩ := hker_ne; exact ⟨w, hw1, hw2⟩
      obtain ⟨w₁, hw₁k, hw₁nz⟩ : ∃ w₁, α₂ w₁ = 0 ∧ α₁ w₁ ≠ 0 := by
        rw [SetLike.not_le_iff_exists] at hker_ne2
        obtain ⟨w, hw1, hw2⟩ := hker_ne2; exact ⟨w, hw1, hw2⟩
      have hd₁_in : d₁ ∈ LinearMap.range (α₁.smulRight d₁ + α₂.smulRight d₂) :=
        ⟨(α₁ w₁)⁻¹ • w₁, by simp [hw₁k, smul_smul, inv_mul_cancel₀ hw₁nz]⟩
      have hd₂_in : d₂ ∈ LinearMap.range (α₁.smulRight d₁ + α₂.smulRight d₂) :=
        ⟨(α₂ w₂)⁻¹ • w₂, by simp [hw₂k, smul_smul, inv_mul_cancel₀ hw₂nz]⟩
      have hsub1 : Submodule.span (ZMod p) {d₁} < LinearMap.range (α₁.smulRight d₁ + α₂.smulRight d₂) := by
        apply lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem d₁ _).mpr hd₁_in)
        intro heq
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (heq.symm ▸ hd₂_in)
        exact hd_ind c hc.symm
      have hlt := Submodule.finrank_lt_finrank_of_lt hsub1
      rw [finrank_span_singleton hd₁] at hlt; omega
    -- Pick nonzero Γ v₁
    obtain ⟨v₁, hv₁⟩ : ∃ v₁, Γ v₁ ≠ 0 := by
      by_contra ha; push_neg at ha
      have htop : (⊤ : Submodule (ZMod p) D₁) ≤ ⊥ := by
        rw [← hspan]; exact iSup_le fun v => by rw [ha v, LinearMap.range_zero]
      have hle := Submodule.finrank_mono htop
      rw [finrank_top, finrank_bot] at hle; omega
    obtain ⟨d₁, α₁, hd₁, hα₁, hΓ₁⟩ := hrank1_factor v₁ hv₁
    -- Pick Γ v₂ with range not ⊆ span {d₁}
    obtain ⟨v₂, hv₂_not⟩ : ∃ v₂, ¬ LinearMap.range (Γ v₂) ≤ Submodule.span (ZMod p) {d₁} := by
      by_contra ha; push_neg at ha
      have htop : (⊤ : Submodule (ZMod p) D₁) ≤ Submodule.span (ZMod p) {d₁} := by
        rw [← hspan]; exact iSup_le ha
      have hle := Submodule.finrank_mono htop
      rw [finrank_top, finrank_span_singleton hd₁] at hle; omega
    have hv₂ : Γ v₂ ≠ 0 := fun h => hv₂_not (by simp [h])
    obtain ⟨d₂, α₂, hd₂, hα₂, hΓ₂⟩ := hrank1_factor v₂ hv₂
    have hd₁₂ : ∀ c : ZMod p, d₂ ≠ c • d₁ := by
      intro c hc; apply hv₂_not; rintro _ ⟨w, rfl⟩
      rw [hΓ₂, LinearMap.smulRight_apply, hc, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hα₁₂ : ∃ c : ZMod p, α₂ = c • α₁ := by
      by_contra ha; push_neg at ha
      have h2 := hsum_indep d₁ d₂ α₁ α₂ hd₁₂ hd₁ ha hα₁
      rw [← hΓ₁, ← hΓ₂, ← map_add] at h2
      have := hm_le1 (v₁ + v₂); omega
    obtain ⟨c₂, hc₂⟩ := hα₁₂
    have hc₂0 : c₂ ≠ 0 := fun h => hα₂ (by simp [hc₂, h])
    -- Pick Γ v₃ with ¬ ker α₁ ≤ ker (Γ v₃)
    obtain ⟨v₃, hv₃_not⟩ : ∃ v₃, ¬ LinearMap.ker α₁ ≤ LinearMap.ker (Γ v₃) := by
      by_contra ha; push_neg at ha
      have hle : LinearMap.ker α₁ ≤ commonKer Γ := le_iInf ha
      have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker α₁)
      have h2 := Submodule.finrank_quotient_add_finrank (commonKer Γ)
      have h3 := Submodule.finrank_mono hle
      have hq : Module.finrank (ZMod p) (W₁ ⧸ LinearMap.ker α₁) ≤ 1 := by
        rw [(LinearMap.quotKerEquivRange α₁).finrank_eq]
        simpa using Submodule.finrank_le (LinearMap.range α₁)
      change Module.finrank (ZMod p) (W₁ ⧸ commonKer Γ) ≥ 2 at hweff2
      omega
    have hv₃ : Γ v₃ ≠ 0 := fun h => hv₃_not (by simp [h])
    obtain ⟨d₃, α₃, hd₃, hα₃, hΓ₃⟩ := hrank1_factor v₃ hv₃
    have hα₁₃ : ∀ c : ZMod p, α₃ ≠ c • α₁ := by
      intro c hc; apply hv₃_not; intro w hw
      rw [LinearMap.mem_ker, hΓ₃, hc]; simp [LinearMap.mem_ker.mp hw]
    have hd₁₃ : ∃ c : ZMod p, d₃ = c • d₁ := by
      by_contra ha; push_neg at ha
      have h2 := hsum_indep d₁ d₃ α₁ α₃ ha hd₁ hα₁₃ hα₁
      rw [← hΓ₁, ← hΓ₃, ← map_add] at h2
      have := hm_le1 (v₁ + v₃); omega
    obtain ⟨c₃, hc₃⟩ := hd₁₃
    have hc₃0 : c₃ ≠ 0 := fun h => hd₃ (by simp [hc₃, h])
    have hd₂₃ : ∀ c : ZMod p, d₃ ≠ c • d₂ := fun c hc => by
      have : c • d₂ = c₃ • d₁ := hc.symm.trans hc₃
      rcases eq_or_ne c 0 with rfl | hc0
      · simp at this; exact hd₃ (hc₃.trans this.symm)
      · exact hd₁₂ (c⁻¹ * c₃) (by rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hc0, one_smul])
    have hα₂₃ : ∀ c : ZMod p, α₃ ≠ c • α₂ := fun c hc =>
      hα₁₃ (c * c₂) (by rw [hc, hc₂, smul_smul])
    have h2 := hsum_indep d₂ d₃ α₂ α₃ hd₂₃ hd₂ hα₂₃ hα₂
    rw [← hΓ₂, ← hΓ₃, ← map_add] at h2
    have := hm_le1 (v₂ + v₃); omega
  exact ⟨hm2, by omega⟩

/-! ### Group-Level Bridge for `Γ₁`, `β₁`, Jacobi Identity, and Burnside Basis -/

/-- Canonical projection from `G` through `V = G/A` to `V₁ = V/pV`. -/
@[expose] public def toV1 (p : ℕ) (G : Type u) [Group G] (g : G) : V1 p G :=
  QuotientAddGroup.mk (Additive.ofMul (Abelianization.of g))

/-- `A` to `W₁` canonical projection. -/
@[expose] public def toW1 (p : ℕ) (G : Type u) [Group G] (a : gamma2 G) : W1 p G :=
  QuotientAddGroup.mk (Additive.ofMul (QuotientGroup.mk a : WQuot G))

/-- `D` to `D₁` canonical projection. -/
@[expose] public def toD1 (p : ℕ) (G : Type u) [Group G] (hclass : gamma4 G = ⊥) (d : gamma3 G) : D1 p G hclass :=
  QuotientAddGroup.mk (Additive.ofMul (d : DQuot G hclass))

public lemma gamma1Map_eval (p : ℕ) {G : Type u} [Group G] (hclass : gamma4 G = ⊥)
    (g : G) (a : gamma2 G) :
    gamma1Map p G hclass (toV1 p G g) (toW1 p G a) =
      toD1 p G hclass ⟨comm a.1 g, comm_mem_g3 a.2 g⟩ := rfl

public lemma toV1_surj (p : ℕ) (G : Type u) [Group G] : Function.Surjective (toV1 p G) := by
  intro x
  refine Quotient.inductionOn' x fun y => ?_
  rcases QuotientGroup.mk_surjective (Additive.toMul y) with ⟨g, hg⟩
  have hy : Additive.ofMul (Abelianization.of g) = y := Additive.toMul.injective hg
  exact ⟨g, congrArg QuotientAddGroup.mk hy⟩

public lemma toW1_surj (p : ℕ) (G : Type u) [Group G] : Function.Surjective (toW1 p G) := by
  intro x
  refine Quotient.inductionOn' x fun y => ?_
  rcases QuotientGroup.mk_surjective (Additive.toMul y) with ⟨a, ha⟩
  have hy : Additive.ofMul (QuotientGroup.mk a : WQuot G) = y := Additive.toMul.injective ha
  exact ⟨a, congrArg QuotientAddGroup.mk hy⟩

public lemma toD1_surj (p : ℕ) (G : Type u) [Group G] (hclass : gamma4 G = ⊥) :
    Function.Surjective (toD1 p G hclass) := by
  intro x
  refine Quotient.inductionOn' x fun y => ?_
  exact ⟨Additive.toMul y, rfl⟩

public lemma gamma1Map_spanning (p : ℕ) {G : Type u} [Group G] (hclass : gamma4 G = ⊥) :
    HasSpanningImage (gamma1Map p G hclass) := by
  rw [HasSpanningImage, eq_top_iff]; intro y hy; clear hy
  obtain ⟨⟨d, hd⟩, rfl⟩ := toD1_surj p G hclass y
  induction hd using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨a, ha, g, -, rfl⟩
    exact Submodule.mem_iSup_of_mem (toV1 p G g) ⟨toW1 p G ⟨a, ha⟩, gamma1Map_eval p hclass g ⟨a, ha⟩⟩
  | one => exact Submodule.zero_mem _
  | mul u v hu hv ihu ihv =>
    have : toD1 p G hclass ⟨u * v, (gamma3 G).mul_mem hu hv⟩ =
        toD1 p G hclass ⟨u, hu⟩ + toD1 p G hclass ⟨v, hv⟩ := rfl
    rw [this]; exact Submodule.add_mem _ ihu ihv
  | inv u hu ihu =>
    have : toD1 p G hclass ⟨u⁻¹, (gamma3 G).inv_mem hu⟩ = -toD1 p G hclass ⟨u, hu⟩ := rfl
    rw [this]; exact Submodule.neg_mem _ ihu

lemma comm_mem_span_beta (p : ℕ) {G : Type u} [Group G] :
    Submodule.span (ZMod p)
      {w : W1 p G | ∃ g h : G, toW1 p G ⟨comm g h, comm_mem_g2 g h⟩ = w} = ⊤ := by
  rw [eq_top_iff]; intro w hw; clear hw
  obtain ⟨⟨a, ha⟩, rfl⟩ := toW1_surj p G w
  induction ha using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨g, -, h, -, rfl⟩
    exact Submodule.subset_span ⟨g, h, rfl⟩
  | one => exact Submodule.zero_mem _
  | mul u v hu hv ihu ihv =>
    have : toW1 p G ⟨u * v, (gamma2 G).mul_mem hu hv⟩ =
        toW1 p G ⟨u, hu⟩ + toW1 p G ⟨v, hv⟩ := rfl
    rw [this]; exact Submodule.add_mem _ ihu ihv
  | inv u hu ihu =>
    have : toW1 p G ⟨u⁻¹, (gamma2 G).inv_mem hu⟩ = -toW1 p G ⟨u, hu⟩ := rfl
    rw [this]; exact Submodule.neg_mem _ ihu

lemma jacobi_gamma1 (p : ℕ) {G : Type u} [Group G] (hclass : gamma4 G = ⊥) (x y z : G) :
    gamma1Map p G hclass (toV1 p G z) (toW1 p G ⟨comm x y, comm_mem_g2 x y⟩) +
    gamma1Map p G hclass (toV1 p G x) (toW1 p G ⟨comm y z, comm_mem_g2 y z⟩) +
    gamma1Map p G hclass (toV1 p G y) (toW1 p G ⟨comm z x, comm_mem_g2 z x⟩) = 0 := by
  have hinv_c : ∀ a b c : G, comm3 a b⁻¹ c = (comm3 a b c)⁻¹ := by
    intro a b c
    have hd : comm a b⁻¹ = (comm a b)⁻¹ * ((comm a b) * comm a b⁻¹) := by group
    have hdm : comm a b * comm a b⁻¹ ∈ gamma3 G := by
      have : comm a b * comm a b⁻¹ = comm (comm a b)⁻¹ b⁻¹ := by simp only [comm]; group
      rw [this]; exact comm_mem_g3 ((gamma2 G).inv_mem (comm_mem_g2 a b)) b⁻¹
    unfold comm3
    rw [hd, class3_comm_mul_left hclass ((gamma2 G).inv_mem (comm_mem_g2 a b)),
      class3_comm_gamma3_left hclass hdm, mul_one]
    have h := class3_comm_mul_left hclass ((gamma2 G).inv_mem (comm_mem_g2 a b)) (a₂ := comm a b) c
    rw [inv_mul_cancel, comm_one_left] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have hw := hall_witt x y z
  have hstrip : ∀ u v t w : G, t⁻¹ * comm3 u v w * t = comm3 u v w := by
    intro u v t w
    rw [← class3_gamma3_central hclass (comm3_mem_g3 u v w) t⁻¹]; group
  rw [hstrip, hstrip, hstrip, hinv_c, hinv_c, hinv_c] at hw
  have hjac : comm3 x y z * comm3 y z x * comm3 z x y = 1 := by
    have c1 := class3_gamma3_central hclass (comm3_mem_g3 x y z) (comm3 y z x)
    have c2 := class3_gamma3_central hclass (comm3_mem_g3 x y z) (comm3 z x y)
    have c3 := class3_gamma3_central hclass (comm3_mem_g3 y z x) (comm3 z x y)
    have hinv := congrArg Inv.inv hw
    simp only [mul_inv_rev, inv_inv, inv_one] at hinv
    calc comm3 x y z * comm3 y z x * comm3 z x y
        = comm3 x y z * (comm3 y z x * comm3 z x y) := mul_assoc _ _ _
      _ = comm3 x y z * (comm3 z x y * comm3 y z x) := by rw [c3]
      _ = (comm3 x y z * comm3 z x y) * comm3 y z x := (mul_assoc _ _ _).symm
      _ = (comm3 z x y * comm3 x y z) * comm3 y z x := by rw [c2]
      _ = comm3 z x y * (comm3 x y z * comm3 y z x) := mul_assoc _ _ _
      _ = comm3 z x y * (comm3 y z x * comm3 x y z) := by rw [c1]
      _ = 1 := hinv
  simp only [gamma1Map_eval]
  have hadd : toD1 p G hclass ⟨comm (comm x y) z, comm_mem_g3 (comm_mem_g2 x y) z⟩ +
      toD1 p G hclass ⟨comm (comm y z) x, comm_mem_g3 (comm_mem_g2 y z) x⟩ +
      toD1 p G hclass ⟨comm (comm z x) y, comm_mem_g3 (comm_mem_g2 z x) y⟩ =
      toD1 p G hclass ⟨comm3 x y z * comm3 y z x * comm3 z x y,
        (gamma3 G).mul_mem ((gamma3 G).mul_mem (comm3_mem_g3 x y z) (comm3_mem_g3 y z x))
          (comm3_mem_g3 z x y)⟩ := rfl
  rw [hadd]
  have h1 : (⟨comm3 x y z * comm3 y z x * comm3 z x y,
      (gamma3 G).mul_mem ((gamma3 G).mul_mem (comm3_mem_g3 x y z) (comm3_mem_g3 y z x))
        (comm3_mem_g3 z x y)⟩ : gamma3 G) = 1 := Subtype.ext hjac
  rw [h1]; rfl

/-- Burnside basis theorem for a finite abelian `p`-group `D`: if `H ≤ D` satisfies
`H ⊔ D^p = D` then `H = D`. -/
public lemma burnside_abelian_pGroup {p : ℕ} {D : Type*} [AddCommGroup D] [Finite D]
    (hpD : ∀ d : D, ∃ k : ℕ, (p ^ k) • d = 0)
    (H : AddSubgroup D) (hH : ∀ d : D, ∃ h ∈ H, ∃ y : D, d = h + p • y) :
    H = ⊤ := by
  have hiter : ∀ (k : ℕ) (d : D), ∃ h ∈ H, ∃ y : D, d = h + (p ^ k) • y := by
    intro k
    induction k with
    | zero => intro d; exact ⟨0, H.zero_mem, d, by simp⟩
    | succ k ih =>
      intro d
      obtain ⟨h₁, hh₁, y₁, rfl⟩ := ih d
      obtain ⟨h₂, hh₂, y₂, rfl⟩ := hH y₁
      refine ⟨h₁ + (p ^ k) • h₂, H.add_mem hh₁ (H.nsmul_mem hh₂ _), y₂, ?_⟩
      rw [nsmul_add, pow_succ', mul_nsmul, add_assoc]
  rw [eq_top_iff]; intro d _
  have hfin : ∃ K : ℕ, ∀ y : D, (p ^ K) • y = 0 := by
    classical
    haveI := Fintype.ofFinite D
    refine ⟨Finset.univ.sup fun y : D => (hpD y).choose, fun y => ?_⟩
    have hle : (hpD y).choose ≤ Finset.univ.sup fun z : D => (hpD z).choose :=
      Finset.le_sup (f := fun z : D => (hpD z).choose) (Finset.mem_univ y)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    rw [hm, pow_add, mul_nsmul, (hpD y).choose_spec, smul_zero]
  obtain ⟨K, hK⟩ := hfin
  obtain ⟨h, hh, y, rfl⟩ := hiter K d
  rwa [hK y, add_zero]

public lemma rhoG_eq_rho_gamma1 (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hclass : gamma4 G = ⊥) (t : ℕ) :
    rhoG G t = rho p (gamma1Map p G hclass) t := by
  let proj1 : G →* Multiplicative (V1 p G) :=
    { toFun := fun g => Multiplicative.ofAdd (toV1 p G g)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let proj : (Fin t → G) →* (Fin t → Multiplicative (V1 p G)) :=
    { toFun := fun u i => proj1 (u i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj := fun v =>
    ⟨fun i => (toV1_surj p G (Multiplicative.toAdd (v i))).choose,
      funext fun i => by
        apply Multiplicative.toAdd.injective
        exact (toV1_surj p G (Multiplicative.toAdd (v i))).choose_spec⟩
  have hiff : ∀ u : Fin t → G,
      (⨆ i : Fin t, commElemSub (gamma2 G) (u i)) = gamma3 G ↔
      (⨆ i : Fin t, LinearMap.range (gamma1Map p G hclass (toV1 p G (u i)))) = ⊤ := by
    intro u
    constructor
    · intro htop; rw [eq_top_iff]; intro y _
      obtain ⟨⟨d, hd⟩, rfl⟩ := toD1_surj p G hclass y
      rw [← htop] at hd
      have hle_i : ∀ i : Fin t, commElemSub (gamma2 G) (u i) ≤ gamma3 G := fun i => by
        rw [commElemSub, Subgroup.closure_le]
        rintro _ ⟨x, hx, rfl⟩; exact comm_mem_g3 hx (u i)
      let S : Subgroup G :=
        { carrier := {g : G | ∃ hg : g ∈ gamma3 G,
            toD1 p G hclass ⟨g, hg⟩ ∈ ⨆ i : Fin t, LinearMap.range (gamma1Map p G hclass (toV1 p G (u i)))}
          one_mem' := ⟨(gamma3 G).one_mem, Submodule.zero_mem _⟩
          mul_mem' := fun ⟨ha, haS⟩ ⟨hb, hbS⟩ => ⟨(gamma3 G).mul_mem ha hb, Submodule.add_mem _ haS hbS⟩
          inv_mem' := fun ⟨ha, haS⟩ => ⟨(gamma3 G).inv_mem ha, Submodule.neg_mem _ haS⟩ }
      have hinc : (⨆ i : Fin t, commElemSub (gamma2 G) (u i)) ≤ S := by
        refine iSup_le fun i => ?_
        rw [commElemSub, Subgroup.closure_le]
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨comm_mem_g3 ha (u i),
          Submodule.mem_iSup_of_mem i ⟨toW1 p G ⟨a, ha⟩, gamma1Map_eval p hclass (u i) ⟨a, ha⟩⟩⟩
      exact (hinc hd).2
    · intro htop
      let H0 := ⨆ i : Fin t, commElemSub (gamma2 G) (u i)
      have hH0_le : H0 ≤ gamma3 G := iSup_le fun i => by
        rw [commElemSub, Subgroup.closure_le]
        rintro _ ⟨a, ha, rfl⟩; exact comm_mem_g3 ha (u i)
      let Hadd : AddSubgroup (Additive (DQuot G hclass)) :=
        { carrier := {x | (Additive.toMul x).1 ∈ H0}
          zero_mem' := H0.one_mem
          add_mem' := fun ha hb => H0.mul_mem ha hb
          neg_mem' := fun ha => H0.inv_mem ha }
      let mkD : Additive (DQuot G hclass) →+ D1 p G hclass :=
        QuotientAddGroup.mk' (pMulSub p (Additive (DQuot G hclass)))
      have hsub_le : (⨆ i : Fin t, LinearMap.range (gamma1Map p G hclass (toV1 p G (u i))) :
          Submodule (ZMod p) (D1 p G hclass)).toAddSubgroup ≤ Hadd.map mkD := by
        intro y hy
        change y ∈ ⨆ i : Fin t, LinearMap.range (gamma1Map p G hclass (toV1 p G (u i))) at hy
        let T : Submodule (ZMod p) (D1 p G hclass) :=
          { (Hadd.map mkD) with
            smul_mem' := fun c x h => by
              change c • x ∈ Hadd.map mkD
              rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
              exact (Hadd.map mkD).nsmul_mem h c.val }
        have hleT : (⨆ i : Fin t, LinearMap.range (gamma1Map p G hclass (toV1 p G (u i)))) ≤ T := by
          refine iSup_le fun i => ?_
          rintro _ ⟨w, rfl⟩
          obtain ⟨a, rfl⟩ := toW1_surj p G w
          rw [gamma1Map_eval]
          refine ⟨Additive.ofMul ⟨comm a.1 (u i), comm_mem_g3 a.2 (u i)⟩, ?_, rfl⟩
          exact le_iSup (fun j => commElemSub (gamma2 G) (u j)) i
            (Subgroup.subset_closure ⟨a.1, a.2, rfl⟩)
        exact hleT hy
      haveI : Finite (DQuot G hclass) := inferInstanceAs (Finite (gamma3 G))
      haveI : Finite (Additive (DQuot G hclass)) := Finite.of_equiv _ Additive.ofMul
      have hHadd_top : Hadd = ⊤ := by
        apply burnside_abelian_pGroup (p := p)
        · intro d
          obtain ⟨k, hk⟩ := hpG (Additive.toMul d).1
          refine ⟨k, ?_⟩
          apply Additive.toMul.injective; apply Subtype.ext
          change (Additive.toMul (p ^ k • d)).1 = 1
          rw [toMul_nsmul]; exact hk
        · intro d
          have hd_mem : mkD d ∈ (⨆ i : Fin t, LinearMap.range (gamma1Map p G hclass (toV1 p G (u i))) :
              Submodule (ZMod p) (D1 p G hclass)) := by rw [htop]; exact Submodule.mem_top
          have hmem : mkD d ∈ Hadd.map mkD := hsub_le hd_mem
          rcases hmem with ⟨h, hh, hhd⟩
          have hdiff : d - h ∈ pMulSub p (Additive (DQuot G hclass)) := by
            have h0 : mkD (d - h) = 0 := by rw [map_sub, hhd, sub_self]
            exact (QuotientAddGroup.eq_zero_iff _).mp h0
          rcases hdiff with ⟨y, hy⟩
          change p • y = d - h at hy
          exact ⟨h, hh, y, by rw [hy]; abel⟩
      apply le_antisymm hH0_le
      intro d hd
      have : Additive.ofMul (⟨d, hd⟩ : DQuot G hclass) ∈ Hadd := by
        rw [hHadd_top]; exact AddSubgroup.mem_top _
      exact this
  unfold rhoG rho
  have hpm := natCard_preimage_mulHom proj hsurj
    (fun v => (⨆ i : Fin t, LinearMap.range (gamma1Map p G hclass (Multiplicative.toAdd (v i)))) = ⊤)
  have hdm := natCard_domain_eq_range_mul_ker proj hsurj
  have hnum1 : Nat.card {u : Fin t → G // (⨆ i, commElemSub (gamma2 G) (u i)) = gamma3 G} =
      Nat.card {u : Fin t → G // (⨆ i, LinearMap.range (gamma1Map p G hclass (Multiplicative.toAdd (proj u i)))) = ⊤} :=
    Nat.card_congr (Equiv.subtypeEquivRight hiff)
  let e : (Fin t → Multiplicative (V1 p G)) ≃ (Fin t → V1 p G) :=
    Equiv.piCongrRight fun _ => Multiplicative.toAdd
  have hnum2 : Nat.card {v : Fin t → Multiplicative (V1 p G) //
        (⨆ i, LinearMap.range (gamma1Map p G hclass (Multiplicative.toAdd (v i)))) = ⊤} =
      Nat.card {v : Fin t → V1 p G // (⨆ i, LinearMap.range (gamma1Map p G hclass (v i))) = ⊤} :=
    Nat.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)
  have hden2 : Nat.card (Fin t → Multiplicative (V1 p G)) = Nat.card (Fin t → V1 p G) :=
    Nat.card_congr e
  have hA : (Nat.card (Fin t → G) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt natCard_pos_of_nonempty)
  haveI : Finite (V1 p G) := finite_V1 p G
  have hB : (Nat.card (Fin t → V1 p G) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt natCard_pos_of_nonempty)
  rw [hnum1, hpm, hnum2, hdm, hden2] at *
  push_cast
  have hk0 : (Nat.card proj.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt natCard_pos_of_nonempty)
  rw [div_eq_div_iff (mul_ne_zero hB hk0) hB]; ring

/-! ### Theorem W0.2 and Corollary W0.3 -/

public theorem theorem_W0_2 (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hclass : gamma4 G = ⊥) (hr : 1 ≤ dRank p G hclass) :
    dRank p G hclass ≤ 2 * wEff p (gamma1Map p G hclass) * maxRank p (gamma1Map p G hclass) ∧
    maxRank p (gamma1Map p G hclass) ≤ wEff p (gamma1Map p G hclass) ∧
    tMin p (gamma1Map p G hclass) ≤ dRank p G hclass - maxRank p (gamma1Map p G hclass) + 1 ∧
    tMin p (gamma1Map p G hclass) ≤ 2 * wEff p (gamma1Map p G hclass) := by
  haveI : Finite (V1 p G) := finite_V1 p G
  haveI : Finite (WQuot G) := finite_WQuot G
  haveI : Finite (W1 p G) := finite_W1 p G
  haveI : Finite (DQuot G hclass) := inferInstanceAs (Finite (gamma3 G))
  haveI : Finite (D1 p G hclass) := finite_D1 p G hclass
  haveI : Finite (W1 p G ⧸ commonKer (gamma1Map p G hclass)) := Quotient.finite _
  haveI : Module.Finite (ZMod p) (W1 p G ⧸ commonKer (gamma1Map p G hclass)) := Module.Finite.of_finite
  haveI : Module.Finite (ZMod p) (D1 p G hclass) := Module.Finite.of_finite
  let Γ := gamma1Map p G hclass
  have hspan : HasSpanningImage Γ := gamma1Map_spanning p hclass
  have hw01 := (lemma_W0_1 p Γ hspan hr).1
  have hm_le_weff : maxRank p Γ ≤ wEff p Γ := by
    obtain ⟨v, hv⟩ := exists_maxRank_attained p Γ
    rw [← hv]
    have hle : commonKer Γ ≤ LinearMap.ker (Γ v) := iInf_le _ v
    haveI : Module.Finite (ZMod p) (W1 p G) := Module.Finite.of_finite
    have h1 := Submodule.finrank_quotient_add_finrank (commonKer Γ)
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (Γ v))
    have h3 := Submodule.finrank_mono hle
    have h4 := (LinearMap.quotKerEquivRange (Γ v)).finrank_eq
    change Module.finrank (ZMod p) (W1 p G ⧸ commonKer Γ) ≥ _
    omega
  -- Choose a basis of W₁ / R_W from images of {toW1 [x, y]}
  let qk := (commonKer Γ).mkQ
  let genSet : Set (W1 p G ⧸ commonKer Γ) :=
    qk '' {w : W1 p G | ∃ x y : G, toW1 p G ⟨comm x y, comm_mem_g2 x y⟩ = w}
  have hgen_top : Submodule.span (ZMod p) genSet = ⊤ := by
    dsimp only [genSet]
    rw [← Submodule.map_span, comm_mem_span_beta, Submodule.map_top]
    exact Submodule.range_mkQ _
  have hex_b : ∃ (k : ℕ) (xs ys : Fin k → G), k = wEff p Γ ∧
      Submodule.span (ZMod p) (Set.range fun a : Fin k => qk (toW1 p G ⟨comm (xs a) (ys a), comm_mem_g2 _ _⟩)) = ⊤ := by
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent (ZMod p) genSet
    haveI : Finite (W1 p G ⧸ commonKer Γ) := Quotient.finite _
    haveI : Finite s := Subtype.finite
    haveI : Fintype s := Fintype.ofFinite s
    let e := Finite.equivFin s
    have hcard : Fintype.card s = wEff p Γ := by
      have htop : Submodule.span (ZMod p) (Set.range (Subtype.val : s → W1 p G ⧸ commonKer Γ)) = ⊤ := by
        rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hs_span, hgen_top]
      have h := finrank_span_eq_card hs_li
      rw [htop, finrank_top] at h; exact h.symm
    have hne : Nat.card s = wEff p Γ := by rw [Nat.card_eq_fintype_card]; exact hcard
    have hpick : ∀ a : Fin (wEff p Γ), ∃ ab : G × G,
        qk (toW1 p G ⟨comm ab.1 ab.2, comm_mem_g2 _ _⟩) = (e.symm (a.cast hne.symm)).1 := by
      intro a
      have hm := hs_sub (e.symm (a.cast hne.symm)).2
      rcases hm with ⟨w, ⟨x, y, rfl⟩, hweq⟩
      exact ⟨(x, y), hweq⟩
    refine ⟨wEff p Γ, fun a => (hpick a).choose.1, fun a => (hpick a).choose.2, rfl, ?_⟩
    rw [eq_top_iff]; intro q _
    have hq : q ∈ Submodule.span (ZMod p) s := by rw [hs_span, hgen_top]; exact Submodule.mem_top
    refine Submodule.span_mono ?_ hq
    intro y hy
    refine ⟨(e ⟨y, hy⟩).cast hne, ?_⟩
    dsimp only
    rw [(hpick _).choose_spec]
    have hcast : Fin.cast hne.symm (Fin.cast hne (e ⟨y, hy⟩)) = e ⟨y, hy⟩ := Fin.ext rfl
    rw [hcast, Equiv.symm_apply_apply]
  obtain ⟨we, xs, ys, hwe_eq, hq_span⟩ := hex_b
  let us : Fin (2 * we) → V1 p G := fun idx =>
    if h : idx.val < we then toV1 p G (xs ⟨idx.val, h⟩) else toV1 p G (ys ⟨idx.val - we, by omega⟩)
  let U := ⨆ i : Fin (2 * we), LinearMap.range (Γ (us i))
  have hU_top : U = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine iSup_le fun v => ?_
    obtain ⟨z, rfl⟩ := toV1_surj p G v
    rintro _ ⟨w, rfl⟩
    have hwq : qk w ∈ Submodule.span (ZMod p)
        (Set.range fun a : Fin we => qk (toW1 p G ⟨comm (xs a) (ys a), comm_mem_g2 _ _⟩)) := by
      rw [hq_span]; exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hwq
    obtain ⟨c, hc⟩ := hwq
    have hdiff : w - ∑ a : Fin we, c a • toW1 p G ⟨comm (xs a) (ys a), comm_mem_g2 _ _⟩ ∈ commonKer Γ := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      change qk _ = 0
      rw [map_sub, map_sum]
      simp_rw [map_smul]
      rw [show (∑ a : Fin we, c a • qk (toW1 p G ⟨comm (xs a) (ys a), comm_mem_g2 _ _⟩)) =
        c.sum (fun a r => r • qk (toW1 p G ⟨comm (xs a) (ys a), comm_mem_g2 _ _⟩)) from
        (Finsupp.sum_fintype c (fun a (r : ZMod p) => r • qk (toW1 p G ⟨comm (xs a) (ys a), comm_mem_g2 _ _⟩))
          (fun a => zero_smul (ZMod p) _)).symm, hc, sub_self]
    have hkill : Γ (toV1 p G z) (w - ∑ a : Fin we, c a • toW1 p G ⟨comm (xs a) (ys a), comm_mem_g2 _ _⟩) = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hdiff (toV1 p G z))
    rw [map_sub, map_sum, sub_eq_zero] at hkill
    rw [hkill]
    refine Submodule.sum_mem U fun a _ => ?_
    rw [map_smul]
    apply Submodule.smul_mem
    have hj := jacobi_gamma1 p hclass (xs a) (ys a) z
    have heq : Γ (toV1 p G z) (toW1 p G ⟨comm (xs a) (ys a), comm_mem_g2 _ _⟩) =
        -(Γ (toV1 p G (xs a)) (toW1 p G ⟨comm (ys a) z, comm_mem_g2 _ _⟩) +
          Γ (toV1 p G (ys a)) (toW1 p G ⟨comm z (xs a), comm_mem_g2 _ _⟩)) := by
      apply eq_neg_of_add_eq_zero_left; simpa [Γ, add_assoc] using hj
    rw [heq]
    apply Submodule.neg_mem
    apply Submodule.add_mem
    · have h1 : us ⟨a.val, by omega⟩ = toV1 p G (xs a) := by simp [us, a.isLt]
      exact Submodule.mem_iSup_of_mem ⟨a.val, by omega⟩ ⟨_, by rw [h1]⟩
    · have h2 : us ⟨we + a.val, by omega⟩ = toV1 p G (ys a) := by
        simp [us, show ¬ we + a.val < we by omega]
      exact Submodule.mem_iSup_of_mem ⟨we + a.val, by omega⟩ ⟨_, by rw [h2]⟩
  have hwe_pos : 1 ≤ we := by
    by_contra h0
    have hwe0 : we = 0 := by omega
    subst hwe0
    haveI : IsEmpty (Fin (2 * 0)) := ⟨fun i => Nat.not_lt_zero i.val i.isLt⟩
    simp only [U, iSup_of_empty] at hU_top
    have : dRank p G hclass = 0 := by rw [dRank, ← finrank_bot (ZMod p) (D1 p G hclass), hU_top, finrank_top]
    omega
  have hr_bound : dRank p G hclass ≤ 2 * wEff p Γ * maxRank p Γ := by
    have h1 := finrank_iSup_le_sum p (fun i : Fin (2 * we) => LinearMap.range (Γ (us i)))
    rw [show (⨆ i, LinearMap.range (Γ (us i))) = U from rfl, hU_top, finrank_top] at h1
    have h2 : ∑ i : Fin (2 * we), Module.finrank (ZMod p) (LinearMap.range (Γ (us i))) ≤
        ∑ _i : Fin (2 * we), maxRank p Γ :=
      Finset.sum_le_sum fun i _ => finrank_range_le_maxRank p Γ (us i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hwe_eq] at h2
    exact le_trans h1 h2
  have ht_2w : tMin p Γ ≤ 2 * wEff p Γ := by
    rw [← hwe_eq]
    exact Nat.sInf_le ⟨by omega, (rho_pos_iff_exists p Γ (2 * we)).mpr ⟨us, hU_top⟩⟩
  exact ⟨hr_bound, hm_le_weff, hw01.2.2.2, ht_2w⟩

/-- Helper: `finrank W₁ ≤ C(finrank V₁, 2)` via alternating bilinear `β₁`. -/
public lemma finrank_W1_le_choose_two (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G] :
    Module.finrank (ZMod p) (W1 p G) ≤ (vRank p G).choose 2 := by
  haveI : Finite (V1 p G) := finite_V1 p G
  haveI : Finite (WQuot G) := finite_WQuot G
  haveI : Finite (W1 p G) := finite_W1 p G
  haveI : Module.Finite (ZMod p) (V1 p G) := Module.Finite.of_finite
  haveI : Module.Finite (ZMod p) (W1 p G) := Module.Finite.of_finite
  haveI : (gamma3 G).Normal := gamma3_is_normal G
  let Q3 := G ⧸ gamma3 G
  let mk3 : G →* Q3 := QuotientGroup.mk' (gamma3 G)
  have hcent : ∀ a ∈ gamma2 G, ∀ q : Q3, mk3 a * q = q * mk3 a := by
    intro a ha q; refine Quotient.inductionOn' q fun g => ?_
    change QuotientGroup.mk (a * g) = QuotientGroup.mk (g * a)
    rw [QuotientGroup.eq]
    have : (a * g)⁻¹ * (g * a) = (comm a g)⁻¹ := by simp [comm]; group
    rw [this]; exact (gamma3 G).inv_mem (comm_mem_g3 ha g)
  have hbeta_r : ∀ g h₁ h₂ : G,
      toW1 p G ⟨comm g (h₁ * h₂), comm_mem_g2 _ _⟩ =
        toW1 p G ⟨comm g h₁, comm_mem_g2 _ _⟩ + toW1 p G ⟨comm g h₂, comm_mem_g2 _ _⟩ := by
    intro g h₁ h₂
    have hm : mk3 (comm g (h₁ * h₂)) = mk3 (comm g h₁ * comm g h₂) := by
      rw [comm_mul_right_exact, map_mul, map_mul, map_mul, map_mul, map_inv,
        ← hcent _ (comm_mem_g2 g h₁) (mk3 h₂)⁻¹]
      have h1 : mk3 (comm g h₁) * (mk3 h₂)⁻¹ * mk3 h₂ = mk3 (comm g h₁) := by group
      rw [h1, hcent _ (comm_mem_g2 g h₂) (mk3 (comm g h₁))]
    have h0 : mk3 ((comm g (h₁ * h₂))⁻¹ * (comm g h₁ * comm g h₂)) = 1 := by
      rw [map_mul, map_inv, hm, inv_mul_cancel]
    have hmem : (comm g (h₁ * h₂))⁻¹ * (comm g h₁ * comm g h₂) ∈ gamma3 G :=
      (QuotientGroup.eq_one_iff _).mp h0
    have hq : (QuotientGroup.mk ⟨comm g (h₁ * h₂), comm_mem_g2 _ _⟩ :
        gamma2 G ⧸ (gamma3 G).subgroupOf (gamma2 G)) =
        QuotientGroup.mk (⟨comm g h₁, comm_mem_g2 _ _⟩ * ⟨comm g h₂, comm_mem_g2 _ _⟩) :=
      QuotientGroup.eq.mpr hmem
    have hqW : (QuotientGroup.mk ⟨comm g (h₁ * h₂), comm_mem_g2 _ _⟩ : WQuot G) =
        (QuotientGroup.mk ⟨comm g h₁, comm_mem_g2 _ _⟩ : WQuot G) *
        (QuotientGroup.mk ⟨comm g h₂, comm_mem_g2 _ _⟩ : WQuot G) := hq
    exact congrArg (fun x : WQuot G => (QuotientAddGroup.mk (Additive.ofMul x) : W1 p G)) hqW
  have hbeta_skew : ∀ g h : G,
      toW1 p G ⟨comm h g, comm_mem_g2 _ _⟩ = -toW1 p G ⟨comm g h, comm_mem_g2 _ _⟩ := by
    intro g h
    have : (⟨comm h g, comm_mem_g2 _ _⟩ : gamma2 G) = ⟨comm g h, comm_mem_g2 _ _⟩⁻¹ :=
      Subtype.ext (comm_swap g h)
    rw [this]; rfl
  have hbeta_l : ∀ g₁ g₂ h : G,
      toW1 p G ⟨comm (g₁ * g₂) h, comm_mem_g2 _ _⟩ =
        toW1 p G ⟨comm g₁ h, comm_mem_g2 _ _⟩ + toW1 p G ⟨comm g₂ h, comm_mem_g2 _ _⟩ := by
    intro g₁ g₂ h
    rw [← neg_inj, ← hbeta_skew, hbeta_r, neg_add, ← hbeta_skew, ← hbeta_skew]
  have hbeta_alt : ∀ g : G, toW1 p G ⟨comm g g, comm_mem_g2 _ _⟩ = 0 := by
    intro g; have : (⟨comm g g, comm_mem_g2 _ _⟩ : gamma2 G) = 1 := Subtype.ext (comm_self_eq_one g)
    rw [this]; rfl
  have hW1p : ∀ w : W1 p G, p • w = 0 := fun w =>
    Quotient.inductionOn' w fun z =>
      Eq.trans ((QuotientAddGroup.mk' (pMulSub p (Additive (WQuot G)))).map_nsmul p z).symm
        ((QuotientAddGroup.eq_zero_iff (N := pMulSub p (Additive (WQuot G))) (p • z)).mpr ⟨z, rfl⟩)
  -- Define bilinear map β₁ : V₁ →ₗ V₁ →ₗ W₁
  let β_r (g : G) : V1 p G →ₗ[ZMod p] W1 p G :=
    let fG : G →* Multiplicative (W1 p G) :=
      { toFun := fun h => Multiplicative.ofAdd (toW1 p G ⟨comm g h, comm_mem_g2 _ _⟩)
        map_one' := by
          apply Multiplicative.toAdd.injective
          have : (⟨comm g 1, comm_mem_g2 _ _⟩ : gamma2 G) = 1 := Subtype.ext (comm_one_right g)
          change toW1 p G ⟨comm g 1, comm_mem_g2 _ _⟩ = 0; rw [this]; rfl
        map_mul' := fun h₁ h₂ => by
          apply Multiplicative.toAdd.injective
          change toW1 p G ⟨comm g (h₁ * h₂), comm_mem_g2 _ _⟩ =
            toW1 p G ⟨comm g h₁, comm_mem_g2 _ _⟩ + toW1 p G ⟨comm g h₂, comm_mem_g2 _ _⟩
          exact hbeta_r g h₁ h₂ }
    let fV : VQuot G →+ W1 p G :=
      { toFun := fun v => Multiplicative.toAdd (Abelianization.lift fG (Additive.toMul v))
        map_zero' := by simp
        map_add' := fun x y => by
          change Multiplicative.toAdd (Abelianization.lift fG (Additive.toMul (x + y))) = _
          rw [toMul_add, map_mul, toAdd_mul] }
    let fV1 : V1 p G →+ W1 p G :=
      QuotientAddGroup.lift (pMulSub p (VQuot G)) fV fun _ ⟨y, hy⟩ => by
        subst hy; change fV (p • y) = 0; rw [fV.map_nsmul]; exact hW1p (fV y)
    fV1.toZModLinearMap p
  have hβr_eval : ∀ g h, β_r g (toV1 p G h) = toW1 p G ⟨comm g h, comm_mem_g2 _ _⟩ :=
    fun _ _ => rfl
  let β₁ : V1 p G →ₗ[ZMod p] (V1 p G →ₗ[ZMod p] W1 p G) :=
    let fG : G →* Multiplicative (V1 p G →ₗ[ZMod p] W1 p G) :=
      { toFun := fun g => Multiplicative.ofAdd (β_r g)
        map_one' := by
          apply Multiplicative.toAdd.injective; ext v
          obtain ⟨h, rfl⟩ := toV1_surj p G v
          change β_r 1 (toV1 p G h) = 0
          rw [hβr_eval]
          have : (⟨comm 1 h, comm_mem_g2 _ _⟩ : gamma2 G) = 1 := Subtype.ext (comm_one_left h)
          rw [this]; rfl
        map_mul' := fun g₁ g₂ => by
          apply Multiplicative.toAdd.injective; ext v
          obtain ⟨h, rfl⟩ := toV1_surj p G v
          change β_r (g₁ * g₂) (toV1 p G h) = β_r g₁ (toV1 p G h) + β_r g₂ (toV1 p G h)
          rw [hβr_eval, hβr_eval, hβr_eval]
          exact hbeta_l g₁ g₂ h }
    let fV : VQuot G →+ (V1 p G →ₗ[ZMod p] W1 p G) :=
      { toFun := fun v => Multiplicative.toAdd (Abelianization.lift fG (Additive.toMul v))
        map_zero' := by simp
        map_add' := fun x y => by
          change Multiplicative.toAdd (Abelianization.lift fG (Additive.toMul (x + y))) = _
          rw [toMul_add, map_mul, toAdd_mul] }
    let fV1 : V1 p G →+ (V1 p G →ₗ[ZMod p] W1 p G) :=
      QuotientAddGroup.lift (pMulSub p (VQuot G)) fV fun _ ⟨y, hy⟩ => by
        subst hy; change fV (p • y) = 0; rw [fV.map_nsmul]
        exact LinearMap.ext fun v => (LinearMap.smul_apply p (fV y) v).trans (hW1p (fV y v))
    fV1.toZModLinearMap p
  have hβ_eval : ∀ g h, β₁ (toV1 p G g) (toV1 p G h) = toW1 p G ⟨comm g h, comm_mem_g2 _ _⟩ :=
    fun _ _ => rfl
  have hβ_alt : ∀ v, β₁ v v = 0 := fun v => by
    obtain ⟨g, rfl⟩ := toV1_surj p G v; exact hbeta_alt g
  have hβ_skew : ∀ u v, β₁ v u = -β₁ u v := fun u v => by
    obtain ⟨g, rfl⟩ := toV1_surj p G u; obtain ⟨h, rfl⟩ := toV1_surj p G v; exact hbeta_skew g h
  let d := Module.finrank (ZMod p) (V1 p G)
  let b := Module.finBasis (ZMod p) (V1 p G)
  let pairs := Finset.univ.filter fun q : Fin d × Fin d => q.1 < q.2
  have hspan_W : Submodule.span (ZMod p)
      ((pairs : Set (Fin d × Fin d)).image fun q => β₁ (b q.1) (b q.2)) = ⊤ := by
    rw [eq_top_iff, ← comm_mem_span_beta p (G := G), Submodule.span_le]
    rintro _ ⟨g, h, rfl⟩
    rw [← hβ_eval, ← b.sum_repr (toV1 p G g), ← b.sum_repr (toV1 p G h), map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [map_sum β₁, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Submodule.subset_span ⟨(i, j), by simp [pairs, hij], rfl⟩
    · rw [hβ_alt]; exact Submodule.zero_mem _
    · rw [hβ_skew]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨(j, i), by simp [pairs, hji], rfl⟩)
  classical
  let S : Finset (W1 p G) := pairs.image fun q => β₁ (b q.1) (b q.2)
  have hS_span : Submodule.span (ZMod p) (S : Set (W1 p G)) = ⊤ := by
    rw [Finset.coe_image]; exact hspan_W
  have hle : Module.finrank (ZMod p) (W1 p G) ≤ S.card := by
    have h1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) (S : Set (W1 p G))) ≤ _ :=
      finrank_span_le_card (S : Set (W1 p G))
    rw [hS_span, finrank_top] at h1
    simpa using h1
  have hcard_im : S.card ≤ pairs.card := Finset.card_image_le
  have hcard_eq : pairs.card = d.choose 2 := by
    have : pairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin d))).card := by
      refine Finset.card_bij (fun q _ => ({q.1, q.2} : Finset (Fin d))) ?_ ?_ ?_
      · intro q hq
        have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt hlt)]
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 : q₁.1 < q₁.2 := (Finset.mem_filter.mp hq₁).2
        have h2 : q₂.1 < q₂.2 := (Finset.mem_filter.mp hq₂).2
        have hm1 : q₁.1 ∈ ({q₂.1, q₂.2} : Finset (Fin d)) := heq ▸ Finset.mem_insert_self _ _
        have hm2 : q₁.2 ∈ ({q₂.1, q₂.2} : Finset (Fin d)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with e1 | e1 <;> rcases hm2 with e2 | e2
        · exact absurd (e1.trans e2.symm) (ne_of_lt h1)
        · exact Prod.ext e1 e2
        · exact absurd (e1 ▸ e2 ▸ h1) (not_lt.mpr (le_of_lt h2))
        · exact absurd (e1.trans e2.symm) (ne_of_lt h1)
      · intro s hs
        rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
        obtain ⟨_, x, y, hxy, rfl⟩ := hs
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), by simp [pairs, hlt], rfl⟩
        · exact ⟨(y, x), by simp [pairs, hgt], Finset.pair_comm y x⟩
    simpa [Finset.card_powersetCard] using this
  exact le_trans hle (le_trans hcard_im (le_of_eq hcard_eq))

public theorem corollary_W0_3 (p : ℕ) [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hpG : IsPGroup p G) (hclass : gamma4 G = ⊥) (hr : 3 ≤ dRank p G hclass) :
    2 ≤ wEff p (gamma1Map p G hclass) ∧
    2 ≤ maxRank p (gamma1Map p G hclass) ∧
    3 ≤ vRank p G ∧
    tMin p (gamma1Map p G hclass) ≤ dRank p G hclass - 1 := by
  haveI : Finite (V1 p G) := finite_V1 p G
  haveI : Finite (WQuot G) := finite_WQuot G
  haveI : Finite (W1 p G) := finite_W1 p G
  haveI : Finite (DQuot G hclass) := inferInstanceAs (Finite (gamma3 G))
  haveI : Finite (D1 p G hclass) := finite_D1 p G hclass
  haveI : Module.Finite (ZMod p) (W1 p G) := Module.Finite.of_finite
  obtain ⟨hr_le, hm_le, _, _⟩ := theorem_W0_2 p hpG hclass (by omega : 1 ≤ dRank p G hclass)
  have hweff2 : 2 ≤ wEff p (gamma1Map p G hclass) := by nlinarith
  have hdr : Module.finrank (ZMod p) (D1 p G hclass) = dRank p G hclass := rfl
  have ⟨hm2, ht_le⟩ := (lemma_W0_1 p (gamma1Map p G hclass) (gamma1Map_spanning p hclass) (by omega)).2
    (by omega) hweff2
  have hw1_ge : wEff p (gamma1Map p G hclass) ≤ Module.finrank (ZMod p) (W1 p G) := by
    have := Submodule.finrank_quotient_add_finrank (commonKer (gamma1Map p G hclass))
    change Module.finrank (ZMod p) (W1 p G ⧸ commonKer _) ≤ _
    omega
  have hch := finrank_W1_le_choose_two p (G := G)
  have hd3 : 3 ≤ vRank p G := by
    by_contra hlt
    have : vRank p G = 0 ∨ vRank p G = 1 ∨ vRank p G = 2 := by omega
    rcases this with h | h | h <;> simp [h] at hch <;> omega
  exact ⟨hweff2, hm2, hd3, ht_le⟩

end AmitWallAMultiletter
