import Conjecture5.Definitions

open scoped BigOperators
open Finset

namespace DeepSelfPlay

section ProofInfra

section MixAux
variable {X : Type*} [Fintype X]

lemma Mix.prob_le_one (p : Mix X) (x : X) : p x ≤ 1 := by
  rw [← p.sum_one]
  exact Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)

lemma Mix.sum_subtype_ne [DecidableEq X] (p : Mix X) (x0 : X) :
    ∑ x : {x // x ≠ x0}, p x.val = 1 - p x0 := by
  have h := Fintype.sum_eq_add_sum_subtype_ne (fun x => p x) x0
  rw [p.sum_one] at h
  linarith

noncomputable def Mix.restrictNe [DecidableEq X] (p : Mix X) (x0 : X) (hw : p x0 < 1) :
    Mix {x // x ≠ x0} where
  prob x := p x.val / (1 - p x0)
  nonneg x := div_nonneg (p.nonneg x.val) (by linarith [p.prob_le_one x0])
  sum_one := by
    rw [← Finset.sum_div, p.sum_subtype_ne x0, div_self (by linarith)]

end MixAux
section Vec
variable {X : Type*} [Fintype X] [Nonempty X]

noncomputable def vecMax (v : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

noncomputable def vecMin (v : X → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty v

lemma le_vecMax (v : X → ℝ) (x : X) : v x ≤ vecMax v :=
  Finset.le_sup' v (Finset.mem_univ x)

lemma vecMax_le (v : X → ℝ) {c : ℝ} (h : ∀ x, v x ≤ c) : vecMax v ≤ c :=
  Finset.sup'_le _ _ (fun x _ => h x)

lemma vecMin_le (v : X → ℝ) (x : X) : vecMin v ≤ v x :=
  Finset.inf'_le v (Finset.mem_univ x)

lemma le_vecMin (v : X → ℝ) {c : ℝ} (h : ∀ x, c ≤ v x) : c ≤ vecMin v :=
  Finset.le_inf' _ _ (fun x _ => h x)

lemma exists_vecMax (v : X → ℝ) : ∃ x, vecMax v = v x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := X)) v
  exact ⟨x, hx⟩

lemma exists_vecMin (v : X → ℝ) : ∃ x, vecMin v = v x := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := X)) v
  exact ⟨x, hx⟩

lemma vecMax_add_const (v : X → ℝ) (c : ℝ) :
    vecMax (fun x => v x + c) = vecMax v + c := by
  apply le_antisymm
  · apply vecMax_le; intro x; linarith [le_vecMax v x]
  · obtain ⟨x, hx⟩ := exists_vecMax v
    calc vecMax v + c = (v x + c) := by rw [hx]
      _ ≤ vecMax (fun x => v x + c) := le_vecMax _ x

lemma vecMin_add_const (v : X → ℝ) (c : ℝ) :
    vecMin (fun x => v x + c) = vecMin v + c := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_vecMin v
    calc vecMin (fun x => v x + c) ≤ v x + c := vecMin_le _ x
      _ = vecMin v + c := by rw [hx]
  · apply le_vecMin; intro x; linarith [vecMin_le v x]

lemma vecMax_sub_const (v : X → ℝ) (c : ℝ) :
    vecMax (fun x => v x - c) = vecMax v - c := by
  simpa [sub_eq_add_neg] using vecMax_add_const v (-c)

lemma vecMin_sub_const (v : X → ℝ) (c : ℝ) :
    vecMin (fun x => v x - c) = vecMin v - c := by
  simpa [sub_eq_add_neg] using vecMin_add_const v (-c)

end Vec

section Bound
variable {A B : Type*} [Fintype A] [Fintype B]
variable (u : A → B → ℝ)

noncomputable def entryBound : ℝ := ∑ a, ∑ b, |u a b|

lemma entryBound_nonneg : 0 ≤ entryBound u := by
  unfold entryBound
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => abs_nonneg _))

lemma abs_u_le_entryBound (a : A) (b : B) : |u a b| ≤ entryBound u := by
  unfold entryBound
  have h1 : |u a b| ≤ ∑ b', |u a b'| := by
    have hterm : ∀ b' ∈ (Finset.univ : Finset B), 0 ≤ |u a b'| := fun b' _ => abs_nonneg _
    exact Finset.single_le_sum hterm (Finset.mem_univ b)
  have h2 : ∑ b', |u a b'| ≤ ∑ a', ∑ b', |u a' b'| := by
    have hterm : ∀ a' ∈ (Finset.univ : Finset A), 0 ≤ ∑ b', |u a' b'| :=
      fun a' _ => Finset.sum_nonneg (fun b' _ => abs_nonneg _)
    exact Finset.single_le_sum hterm (Finset.mem_univ a)
  exact h1.trans h2

lemma abs_u_le_entryBound' (a : A) (b : B) : u a b ≤ entryBound u :=
  (abs_le.mp (abs_u_le_entryBound u a b)).2

lemma neg_entryBound_le_u (a : A) (b : B) : -entryBound u ≤ u a b :=
  (abs_le.mp (abs_u_le_entryBound u a b)).1

end Bound



section SystemDefs
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

structure ApproxSystem (u : A → B → ℝ) where
  U : ℕ → A → ℝ
  V : ℕ → B → ℝ
  α : ℕ → Mix A
  β : ℕ → Mix B
  U0_nonpos : ∀ a, U 0 a ≤ 0
  V0_nonneg : ∀ b, 0 ≤ V 0 b
  U0_max : vecMax (U 0) = 0
  V0_min : vecMin (V 0) = 0
  U_step : ∀ t a, U (t + 1) a = U t a + payoff u (Mix.pure a) (β t)
  V_step : ∀ t b, V (t + 1) b = V t b + payoff u (α t) (Mix.pure b)

variable {u : A → B → ℝ}

noncomputable def gapAt (S : ApproxSystem u) (t : ℕ) : ℝ :=
  vecMax (S.U t) - vecMin (S.V t)

noncomputable def rowErr (S : ApproxSystem u) (t : ℕ) : ℝ :=
  vecMax (S.U t) - ∑ a, S.α t a * S.U t a

noncomputable def colErr (S : ApproxSystem u) (t : ℕ) : ℝ :=
  ∑ b, S.β t b * S.V t b - vecMin (S.V t)

def ErrBound (S : ApproxSystem u) (N : ℕ) (δ : ℝ) : Prop :=
  ∀ t < N, rowErr S t ≤ δ * N ∧ colErr S t ≤ δ * N

lemma abs_payoff_pure_left_le_entryBound' (a : A) (q : Mix B) :
    |payoff u (Mix.pure a) q| ≤ entryBound u := by
  rw [payoff_pure_left]
  calc |∑ b, q b * u a b| ≤ ∑ b, |q b * u a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b, q b * |u a b| := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [abs_mul, abs_of_nonneg (q.nonneg b)]
    _ ≤ ∑ b, |u a b| := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        have h1 : 0 ≤ q b := q.nonneg b
        have h2 : q b ≤ 1 := Mix.prob_le_one q b
        nlinarith [abs_nonneg (u a b)]
    _ ≤ entryBound u := by
        unfold entryBound
        have hterm : ∀ a' ∈ (Finset.univ : Finset A), 0 ≤ ∑ b', |u a' b'| :=
          fun a' _ => Finset.sum_nonneg (fun b' _ => abs_nonneg _)
        exact Finset.single_le_sum hterm (Finset.mem_univ a)

lemma abs_payoff_pure_right_le_entryBound' (p : Mix A) (b : B) :
    |payoff u p (Mix.pure b)| ≤ entryBound u := by
  rw [payoff_pure_right]
  calc |∑ a, p a * u a b| ≤ ∑ a, |p a * u a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, p a * |u a b| := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [abs_mul, abs_of_nonneg (p.nonneg a)]
    _ ≤ ∑ a, |u a b| := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have h1 : 0 ≤ p a := p.nonneg a
        have h2 : p a ≤ 1 := Mix.prob_le_one p a
        nlinarith [abs_nonneg (u a b)]
    _ ≤ entryBound u := by
        unfold entryBound
        calc ∑ a, |u a b| ≤ ∑ a, ∑ b', |u a b'| := by
              refine Finset.sum_le_sum (fun a _ => ?_)
              have hterm : ∀ b' ∈ (Finset.univ : Finset B), 0 ≤ |u a b'| :=
                fun b' _ => abs_nonneg _
              exact Finset.single_le_sum hterm (Finset.mem_univ b)
          _ = entryBound u := rfl

lemma step_U_abs (S : ApproxSystem u) (t : ℕ) (a : A) :
    |S.U (t + 1) a - S.U t a| ≤ entryBound u := by
  rw [S.U_step t a, add_sub_cancel_left]
  exact abs_payoff_pure_left_le_entryBound' a (S.β t)

lemma step_V_abs (S : ApproxSystem u) (t : ℕ) (b : B) :
    |S.V (t + 1) b - S.V t b| ≤ entryBound u := by
  rw [S.V_step t b, add_sub_cancel_left]
  exact abs_payoff_pure_right_le_entryBound' (S.α t) b

lemma U_add_abs_le (S : ApproxSystem u) (h k : ℕ) (a : A) :
    |S.U (h + k) a - S.U h a| ≤ (k : ℝ) * entryBound u := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : S.U (h + (k + 1)) a = S.U (h + k) a + payoff u (Mix.pure a) (S.β (h + k)) := by
        rw [← Nat.add_assoc, S.U_step]
      rw [hstep]
      have hsplit : S.U (h + k) a + payoff u (Mix.pure a) (S.β (h + k)) - S.U h a
          = (S.U (h + k) a - S.U h a) + payoff u (Mix.pure a) (S.β (h + k)) := by ring
      rw [hsplit]
      calc |(S.U (h + k) a - S.U h a) + payoff u (Mix.pure a) (S.β (h + k))|
          ≤ |S.U (h + k) a - S.U h a| + |payoff u (Mix.pure a) (S.β (h + k))| := abs_add_le _ _
        _ ≤ (k : ℝ) * entryBound u + entryBound u := by
              exact add_le_add ih (abs_payoff_pure_left_le_entryBound' a _)
        _ = ((k + 1 : ℕ) : ℝ) * entryBound u := by push_cast; ring

lemma V_add_abs_le (S : ApproxSystem u) (h k : ℕ) (b : B) :
    |S.V (h + k) b - S.V h b| ≤ (k : ℝ) * entryBound u := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : S.V (h + (k + 1)) b = S.V (h + k) b + payoff u (S.α (h + k)) (Mix.pure b) := by
        rw [← Nat.add_assoc, S.V_step]
      rw [hstep]
      have hsplit : S.V (h + k) b + payoff u (S.α (h + k)) (Mix.pure b) - S.V h b
          = (S.V (h + k) b - S.V h b) + payoff u (S.α (h + k)) (Mix.pure b) := by ring
      rw [hsplit]
      calc |(S.V (h + k) b - S.V h b) + payoff u (S.α (h + k)) (Mix.pure b)|
          ≤ |S.V (h + k) b - S.V h b| + |payoff u (S.α (h + k)) (Mix.pure b)| := abs_add_le _ _
        _ ≤ (k : ℝ) * entryBound u + entryBound u := by
              exact add_le_add ih (abs_payoff_pure_right_le_entryBound' _ b)
        _ = ((k + 1 : ℕ) : ℝ) * entryBound u := by push_cast; ring

lemma U_eq_sum (S : ApproxSystem u) (N : ℕ) (a : A) :
    S.U N a = S.U 0 a + ∑ t ∈ Finset.range N, payoff u (Mix.pure a) (S.β t) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      exact S.U_step N a

lemma V_eq_sum (S : ApproxSystem u) (N : ℕ) (b : B) :
    S.V N b = S.V 0 b + ∑ t ∈ Finset.range N, payoff u (S.α t) (Mix.pure b) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      exact S.V_step N b

lemma gap_trivial_bound (S : ApproxSystem u) (N : ℕ) :
    gapAt S N ≤ 2 * (N : ℝ) * entryBound u := by
  have hM := entryBound_nonneg u
  have hU : vecMax (S.U N) ≤ (N : ℝ) * entryBound u := by
    apply vecMax_le
    intro a
    rw [U_eq_sum]
    have h0 := S.U0_nonpos a
    have hsum : ∑ t ∈ Finset.range N, payoff u (Mix.pure a) (S.β t) ≤
        ∑ _t ∈ Finset.range N, entryBound u := by
      refine Finset.sum_le_sum (fun t _ => ?_)
      exact (abs_le.mp (abs_payoff_pure_left_le_entryBound' a (S.β t))).2
    have hconst : ∑ _t ∈ Finset.range N, entryBound u = (N : ℝ) * entryBound u := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hV : -(N : ℝ) * entryBound u ≤ vecMin (S.V N) := by
    apply le_vecMin
    intro b
    rw [V_eq_sum]
    have h0 := S.V0_nonneg b
    have hsum : ∑ t ∈ Finset.range N, (-(entryBound u)) ≤
        ∑ t ∈ Finset.range N, payoff u (S.α t) (Mix.pure b) := by
      refine Finset.sum_le_sum (fun t _ => ?_)
      exact (abs_le.mp (abs_payoff_pure_right_le_entryBound' (S.α t) b)).1
    have hconst : ∑ _t ∈ Finset.range N, (-(entryBound u)) = -((N : ℝ) * entryBound u) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  unfold gapAt
  linarith

end SystemDefs



section WeightedAvg
variable {X : Type*} [Fintype X] [Nonempty X]

lemma weighted_avg_le_vecMax (w : X → ℝ) (v : X → ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) :
    ∑ x, w x * v x ≤ vecMax v := by
  calc ∑ x, w x * v x
      ≤ ∑ x, w x * vecMax v := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        exact mul_le_mul_of_nonneg_left (le_vecMax v x) (hw0 x)
    _ = (∑ x, w x) * vecMax v := by rw [Finset.sum_mul]
    _ = vecMax v := by rw [hw1, one_mul]

lemma vecMin_le_weighted_avg (w : X → ℝ) (v : X → ℝ)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) :
    vecMin v ≤ ∑ x, w x * v x := by
  calc vecMin v
      = (∑ x, w x) * vecMin v := by rw [hw1, one_mul]
    _ = ∑ x, w x * vecMin v := by rw [Finset.sum_mul]
    _ ≤ ∑ x, w x * v x := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        exact mul_le_mul_of_nonneg_left (vecMin_le v x) (hw0 x)

end WeightedAvg

section CrossIneq
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {u : A → B → ℝ}

lemma weighted_sum_U (S : ApproxSystem u) (N : ℕ) (hN : 0 < N) (w : A → ℝ) :
    ∑ a, w a * S.U N a
      = ∑ a, w a * S.U 0 a
        + (N : ℝ) * ∑ a, ∑ b, w a * ((∑ t ∈ Finset.range N, S.β t b) / (N : ℝ)) * u a b := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  calc ∑ a, w a * S.U N a
      = ∑ a, w a * (S.U 0 a + ∑ t ∈ Finset.range N, payoff u (Mix.pure a) (S.β t)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [U_eq_sum]
    _ = ∑ a, w a * S.U 0 a
          + ∑ a, w a * ∑ t ∈ Finset.range N, payoff u (Mix.pure a) (S.β t) := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib]
    _ = ∑ a, w a * S.U 0 a
          + ∑ a, ∑ t ∈ Finset.range N, w a * payoff u (Mix.pure a) (S.β t) := by
          congr 1
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
    _ = ∑ a, w a * S.U 0 a
          + ∑ t ∈ Finset.range N, ∑ a, w a * payoff u (Mix.pure a) (S.β t) := by
          congr 1; rw [Finset.sum_comm]
    _ = ∑ a, w a * S.U 0 a
          + ∑ t ∈ Finset.range N, ∑ a, ∑ b, w a * (S.β t b * u a b) := by
          congr 1
          refine Finset.sum_congr rfl (fun t _ => ?_)
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [payoff_pure_left, Finset.mul_sum]
    _ = ∑ a, w a * S.U 0 a
          + ∑ a, ∑ b, w a * (∑ t ∈ Finset.range N, S.β t b) * u a b := by
          congr 1
          calc ∑ t ∈ Finset.range N, ∑ a, ∑ b, w a * (S.β t b * u a b)
              = ∑ a, ∑ t ∈ Finset.range N, ∑ b, w a * (S.β t b * u a b) := by
                  rw [Finset.sum_comm]
            _ = ∑ a, ∑ b, ∑ t ∈ Finset.range N, w a * (S.β t b * u a b) := by
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [Finset.sum_comm]
            _ = ∑ a, ∑ b, w a * (∑ t ∈ Finset.range N, S.β t b) * u a b := by
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  have : ∑ t ∈ Finset.range N, w a * (S.β t b * u a b)
                      = w a * (∑ t ∈ Finset.range N, S.β t b) * u a b := by
                    rw [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl (fun t _ => ?_)
                    ring
                  exact this
    _ = ∑ a, w a * S.U 0 a
          + (N : ℝ) * ∑ a, ∑ b, w a * ((∑ t ∈ Finset.range N, S.β t b) / (N : ℝ)) * u a b := by
          congr 1
          have hinner : ∀ a b,
              w a * (∑ t ∈ Finset.range N, S.β t b) * u a b
              = (N : ℝ) * (w a * ((∑ t ∈ Finset.range N, S.β t b) / (N : ℝ)) * u a b) := by
            intro a b
            field_simp [hNne]
          simp_rw [hinner]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]

lemma weighted_sum_V (S : ApproxSystem u) (N : ℕ) (hN : 0 < N) (w : B → ℝ) :
    ∑ b, w b * S.V N b
      = ∑ b, w b * S.V 0 b
        + (N : ℝ) * ∑ a, ∑ b, ((∑ t ∈ Finset.range N, S.α t a) / (N : ℝ)) * w b * u a b := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  calc ∑ b, w b * S.V N b
      = ∑ b, w b * (S.V 0 b + ∑ t ∈ Finset.range N, payoff u (S.α t) (Mix.pure b)) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [V_eq_sum]
    _ = ∑ b, w b * S.V 0 b
          + ∑ b, w b * ∑ t ∈ Finset.range N, payoff u (S.α t) (Mix.pure b) := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib]
    _ = ∑ b, w b * S.V 0 b
          + ∑ b, ∑ t ∈ Finset.range N, w b * payoff u (S.α t) (Mix.pure b) := by
          congr 1
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.mul_sum]
    _ = ∑ b, w b * S.V 0 b
          + ∑ t ∈ Finset.range N, ∑ b, w b * payoff u (S.α t) (Mix.pure b) := by
          congr 1; rw [Finset.sum_comm]
    _ = ∑ b, w b * S.V 0 b
          + ∑ t ∈ Finset.range N, ∑ a, ∑ b, (S.α t a * w b) * u a b := by
          congr 1
          refine Finset.sum_congr rfl (fun t _ => ?_)
          calc ∑ b, w b * payoff u (S.α t) (Mix.pure b)
              = ∑ b, w b * ∑ a, S.α t a * u a b := by
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [payoff_pure_right]
            _ = ∑ b, ∑ a, w b * (S.α t a * u a b) := by
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [Finset.mul_sum]
            _ = ∑ a, ∑ b, w b * (S.α t a * u a b) := by rw [Finset.sum_comm]
            _ = ∑ a, ∑ b, (S.α t a * w b) * u a b := by
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  ring
    _ = ∑ b, w b * S.V 0 b
          + ∑ a, ∑ b, (∑ t ∈ Finset.range N, S.α t a) * w b * u a b := by
          congr 1
          calc ∑ t ∈ Finset.range N, ∑ a, ∑ b, (S.α t a * w b) * u a b
              = ∑ a, ∑ t ∈ Finset.range N, ∑ b, (S.α t a * w b) * u a b := by
                  rw [Finset.sum_comm]
            _ = ∑ a, ∑ b, ∑ t ∈ Finset.range N, (S.α t a * w b) * u a b := by
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [Finset.sum_comm]
            _ = ∑ a, ∑ b, (∑ t ∈ Finset.range N, S.α t a) * w b * u a b := by
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ b, w b * S.V 0 b
          + (N : ℝ) * ∑ a, ∑ b, ((∑ t ∈ Finset.range N, S.α t a) / (N : ℝ)) * w b * u a b := by
          congr 1
          have hinner : ∀ a b,
              (∑ t ∈ Finset.range N, S.α t a) * w b * u a b
              = (N : ℝ) * (((∑ t ∈ Finset.range N, S.α t a) / (N : ℝ)) * w b * u a b) := by
            intro a b
            field_simp [hNne]
          simp_rw [hinner]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]

lemma cross_vecMin_le_vecMax (S : ApproxSystem u) (N : ℕ) :
    vecMin (S.U N) ≤ vecMax (S.V N) := by
  by_cases hN : N = 0
  · subst hN
    have hU : vecMin (S.U 0) ≤ 0 := by
      let a : A := Classical.arbitrary A
      exact le_trans (vecMin_le (S.U 0) a) (S.U0_nonpos a)
    have hV : 0 ≤ vecMax (S.V 0) := by
      let b : B := Classical.arbitrary B
      exact le_trans (S.V0_nonneg b) (le_vecMax (S.V 0) b)
    linarith
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hNpos)
    let Aw : A → ℝ := fun a => (∑ t ∈ Finset.range N, S.α t a) / (N : ℝ)
    let Bw : B → ℝ := fun b => (∑ t ∈ Finset.range N, S.β t b) / (N : ℝ)
    have hAw0 : ∀ a, 0 ≤ Aw a := fun a =>
      div_nonneg (Finset.sum_nonneg (fun t _ => (S.α t).nonneg a)) (Nat.cast_nonneg N)
    have hBw0 : ∀ b, 0 ≤ Bw b := fun b =>
      div_nonneg (Finset.sum_nonneg (fun t _ => (S.β t).nonneg b)) (Nat.cast_nonneg N)
    have hAw1 : ∑ a, Aw a = 1 := by
      unfold Aw
      rw [← Finset.sum_div]
      have hswap : ∑ a, ∑ t ∈ Finset.range N, S.α t a
          = ∑ t ∈ Finset.range N, ∑ a, S.α t a := by rw [Finset.sum_comm]
      rw [hswap]
      have hterm : ∑ t ∈ Finset.range N, ∑ a, S.α t a = (N : ℝ) := by
        calc ∑ t ∈ Finset.range N, ∑ a, S.α t a
            = ∑ t ∈ Finset.range N, (1 : ℝ) := by
                refine Finset.sum_congr rfl (fun t _ => ?_)
                exact (S.α t).sum_one
          _ = (N : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hterm, div_self hNne]
    have hBw1 : ∑ b, Bw b = 1 := by
      unfold Bw
      rw [← Finset.sum_div]
      have hswap : ∑ b, ∑ t ∈ Finset.range N, S.β t b
          = ∑ t ∈ Finset.range N, ∑ b, S.β t b := by rw [Finset.sum_comm]
      rw [hswap]
      have hterm : ∑ t ∈ Finset.range N, ∑ b, S.β t b = (N : ℝ) := by
        calc ∑ t ∈ Finset.range N, ∑ b, S.β t b
            = ∑ t ∈ Finset.range N, (1 : ℝ) := by
                refine Finset.sum_congr rfl (fun t _ => ?_)
                exact (S.β t).sum_one
          _ = (N : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hterm, div_self hNne]
    let cross : ℝ := ∑ a, ∑ b, Aw a * Bw b * u a b
    have hU := weighted_sum_U S N hNpos Aw
    have hU0_le : ∑ a, Aw a * S.U 0 a ≤ 0 := by
      calc ∑ a, Aw a * S.U 0 a
          ≤ ∑ a, Aw a * 0 := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            exact mul_le_mul_of_nonneg_left (S.U0_nonpos a) (hAw0 a)
        _ = 0 := by simp
    have hminU : vecMin (S.U N) ≤ ∑ a, Aw a * S.U N a :=
      vecMin_le_weighted_avg Aw (S.U N) hAw0 hAw1
    have hminU_le_cross : vecMin (S.U N) ≤ (N : ℝ) * cross := by
      have : ∑ a, Aw a * S.U N a = ∑ a, Aw a * S.U 0 a + (N : ℝ) * cross := hU
      linarith
    have hV := weighted_sum_V S N hNpos Bw
    have hV0_ge : 0 ≤ ∑ b, Bw b * S.V 0 b := by
      exact Finset.sum_nonneg (fun b _ => mul_nonneg (hBw0 b) (S.V0_nonneg b))
    have hmaxV : ∑ b, Bw b * S.V N b ≤ vecMax (S.V N) :=
      weighted_avg_le_vecMax Bw (S.V N) hBw0 hBw1
    have hcross_le_maxV : (N : ℝ) * cross ≤ vecMax (S.V N) := by
      have : ∑ b, Bw b * S.V N b = ∑ b, Bw b * S.V 0 b + (N : ℝ) * cross := hV
      linarith
    linarith

end CrossIneq



section Eligibility
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {u : A → B → ℝ}

lemma U_abs_le_of_le (S : ApproxSystem u) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (a : A) :
    |S.U t₂ a - S.U t₁ a| ≤ ((t₂ - t₁ : ℕ) : ℝ) * entryBound u := by
  have h : t₂ = t₁ + (t₂ - t₁) := (Nat.add_sub_of_le hle).symm
  conv_lhs => rw [h]
  exact U_add_abs_le S t₁ (t₂ - t₁) a

lemma V_abs_le_of_le (S : ApproxSystem u) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (b : B) :
    |S.V t₂ b - S.V t₁ b| ≤ ((t₂ - t₁ : ℕ) : ℝ) * entryBound u := by
  have h : t₂ = t₁ + (t₂ - t₁) := (Nat.add_sub_of_le hle).symm
  conv_lhs => rw [h]
  exact V_add_abs_le S t₁ (t₂ - t₁) b

lemma U_le_of_le_add (S : ApproxSystem u) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (a : A) :
    S.U t₂ a ≤ S.U t₁ a + ((t₂ - t₁ : ℕ) : ℝ) * entryBound u := by
  have h := (abs_le.mp (U_abs_le_of_le S hle a)).2
  linarith

lemma U_le_of_le_sub (S : ApproxSystem u) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (a : A) :
    S.U t₁ a - ((t₂ - t₁ : ℕ) : ℝ) * entryBound u ≤ S.U t₂ a := by
  have h := (abs_le.mp (U_abs_le_of_le S hle a)).1
  linarith

lemma V_le_of_le_add (S : ApproxSystem u) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (b : B) :
    S.V t₂ b ≤ S.V t₁ b + ((t₂ - t₁ : ℕ) : ℝ) * entryBound u := by
  have h := (abs_le.mp (V_abs_le_of_le S hle b)).2
  linarith

lemma V_le_of_le_sub (S : ApproxSystem u) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (b : B) :
    S.V t₁ b - ((t₂ - t₁ : ℕ) : ℝ) * entryBound u ≤ S.V t₂ b := by
  have h := (abs_le.mp (V_abs_le_of_le S hle b)).1
  linarith

lemma V_le_of_le_add' (S : ApproxSystem u) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (b : B) :
    S.V t₁ b ≤ S.V t₂ b + ((t₂ - t₁ : ℕ) : ℝ) * entryBound u := by
  have h := (abs_le.mp (V_abs_le_of_le S hle b)).1
  linarith

def RowsEligible (S : ApproxSystem u) (h n : ℕ) (ρ : ℝ) : Prop :=
  ∀ a : A, ∃ t : ℕ, h ≤ t ∧ t ≤ n ∧ vecMax (S.U t) - S.U t a ≤ ρ

def ColsEligible (S : ApproxSystem u) (h n : ℕ) (ρ : ℝ) : Prop :=
  ∀ b : B, ∃ t : ℕ, h ≤ t ∧ t ≤ n ∧ S.V t b - vecMin (S.V t) ≤ ρ

lemma row_range_le_of_eligible (S : ApproxSystem u) {h n : ℕ} (hhn : h ≤ n) {ρ : ℝ}
    (helig : RowsEligible S h n ρ) :
    vecMax (S.U n) - vecMin (S.U n) ≤ 2 * ((n - h : ℕ) : ℝ) * entryBound u + ρ := by
  have hM := entryBound_nonneg u
  have hall : ∀ a, vecMax (S.U n) - (2 * ((n - h : ℕ) : ℝ) * entryBound u + ρ) ≤ S.U n a := by
    intro a
    obtain ⟨t, ht1, ht2, hta⟩ := helig a
    have hsub : S.U n a ≥ S.U t a - ((n - t : ℕ) : ℝ) * entryBound u :=
      U_le_of_le_sub S ht2 a
    have hmax_t : vecMax (S.U t) ≥ vecMax (S.U n) - ((n - t : ℕ) : ℝ) * entryBound u := by
      obtain ⟨a', ha'⟩ := exists_vecMax (S.U n)
      have h1 : S.U n a' ≤ S.U t a' + ((n - t : ℕ) : ℝ) * entryBound u :=
        U_le_of_le_add S ht2 a'
      have h2 : S.U t a' ≤ vecMax (S.U t) := le_vecMax (S.U t) a'
      rw [← ha'] at h1
      linarith
    have hnt : ((n - t : ℕ) : ℝ) ≤ ((n - h : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_le_sub_left ht1 n)
    have hUta : vecMax (S.U t) - ρ ≤ S.U t a := by linarith
    nlinarith
  have hmin : vecMax (S.U n) - (2 * ((n - h : ℕ) : ℝ) * entryBound u + ρ) ≤ vecMin (S.U n) :=
    le_vecMin (S.U n) hall
  linarith

lemma col_range_le_of_eligible (S : ApproxSystem u) {h n : ℕ} (hhn : h ≤ n) {ρ : ℝ}
    (helig : ColsEligible S h n ρ) :
    vecMax (S.V n) - vecMin (S.V n) ≤ 2 * ((n - h : ℕ) : ℝ) * entryBound u + ρ := by
  have hM := entryBound_nonneg u
  have hall : ∀ b, S.V n b ≤ vecMin (S.V n) + (2 * ((n - h : ℕ) : ℝ) * entryBound u + ρ) := by
    intro b
    obtain ⟨t, ht1, ht2, htb⟩ := helig b
    have hsub : S.V n b ≤ S.V t b + ((n - t : ℕ) : ℝ) * entryBound u :=
      V_le_of_le_add S ht2 b
    have hmin_t : vecMin (S.V t) ≤ vecMin (S.V n) + ((n - t : ℕ) : ℝ) * entryBound u := by
      obtain ⟨b', hb'⟩ := exists_vecMin (S.V n)
      have h1 : S.V t b' ≤ S.V n b' + ((n - t : ℕ) : ℝ) * entryBound u :=
        V_le_of_le_add' S ht2 b'
      have h2 : vecMin (S.V t) ≤ S.V t b' := vecMin_le (S.V t) b'
      rw [← hb'] at h1
      linarith
    have hnt : ((n - t : ℕ) : ℝ) ≤ ((n - h : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_le_sub_left ht1 n)
    have hVtb : S.V t b ≤ vecMin (S.V t) + ρ := by linarith
    nlinarith
  have hmax : vecMax (S.V n) ≤ vecMin (S.V n) + (2 * ((n - h : ℕ) : ℝ) * entryBound u + ρ) :=
    vecMax_le (S.V n) hall
  linarith

lemma gap_le_of_eligible (S : ApproxSystem u) {h n : ℕ} (hhn : h ≤ n) {ρ : ℝ}
    (hR : RowsEligible S h n ρ) (hC : ColsEligible S h n ρ) :
    gapAt S n ≤ 4 * ((n - h : ℕ) : ℝ) * entryBound u + 2 * ρ := by
  have h1 := row_range_le_of_eligible S hhn hR
  have h2 := col_range_le_of_eligible S hhn hC
  have h3 := cross_vecMin_le_vecMax S n
  unfold gapAt
  linarith

lemma row_weight_le (S : ApproxSystem u) (t : ℕ) (a0 : A) {ρ E : ℝ}
    (hρ : 0 < ρ)
    (hin : S.U t a0 < vecMax (S.U t) - ρ)
    (herr : rowErr S t ≤ E) :
    S.α t a0 ≤ E / ρ := by
  classical
  let p := S.α t
  let w := p a0
  let Mx := vecMax (S.U t)
  let u0 := S.U t a0
  have hw0 : 0 ≤ w := p.nonneg a0
  have hsum_split : ∑ a, p a * S.U t a
      = w * u0 + ∑ a' : {a // a ≠ a0}, p a'.val * S.U t a'.val := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun a => p a * S.U t a) a0]
  have hrest : ∑ a' : {a // a ≠ a0}, p a'.val * S.U t a'.val ≤ (1 - w) * Mx := by
    have hterm : ∀ a' : {a // a ≠ a0}, p a'.val * S.U t a'.val ≤ p a'.val * Mx := by
      intro a'
      exact mul_le_mul_of_nonneg_left (le_vecMax (S.U t) a'.val) (p.nonneg a'.val)
    calc ∑ a' : {a // a ≠ a0}, p a'.val * S.U t a'.val
        ≤ ∑ a' : {a // a ≠ a0}, p a'.val * Mx := Finset.sum_le_sum (fun a' _ => hterm a')
      _ = (∑ a' : {a // a ≠ a0}, p a'.val) * Mx := by rw [Finset.sum_mul]
      _ = (1 - w) * Mx := by rw [Mix.sum_subtype_ne p a0]
  have hrow : Mx - ∑ a, p a * S.U t a ≤ E := herr
  have hineq : Mx - E ≤ w * u0 + (1 - w) * Mx := by
    have := hsum_split
    linarith
  have hprod : w * (Mx - u0) ≤ E := by
    have h1 : Mx - (w * u0 + (1 - w) * Mx) = w * (Mx - u0) := by ring
    linarith
  have hgap : ρ ≤ Mx - u0 := by linarith
  have hwρ : w * ρ ≤ E := by
    have : w * ρ ≤ w * (Mx - u0) := mul_le_mul_of_nonneg_left hgap hw0
    linarith
  rw [le_div_iff₀ hρ]
  exact hwρ

lemma col_weight_le (S : ApproxSystem u) (t : ℕ) (b0 : B) {ρ E : ℝ}
    (hρ : 0 < ρ)
    (hin : vecMin (S.V t) + ρ < S.V t b0)
    (herr : colErr S t ≤ E) :
    S.β t b0 ≤ E / ρ := by
  classical
  let p := S.β t
  let w := p b0
  let Mn := vecMin (S.V t)
  let v0 := S.V t b0
  have hw0 : 0 ≤ w := p.nonneg b0
  have hsum_split : ∑ b, p b * S.V t b
      = w * v0 + ∑ b' : {b // b ≠ b0}, p b'.val * S.V t b'.val := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun b => p b * S.V t b) b0]
  have hrest : (1 - w) * Mn ≤ ∑ b' : {b // b ≠ b0}, p b'.val * S.V t b'.val := by
    have hterm : ∀ b' : {b // b ≠ b0}, p b'.val * Mn ≤ p b'.val * S.V t b'.val := by
      intro b'
      exact mul_le_mul_of_nonneg_left (vecMin_le (S.V t) b'.val) (p.nonneg b'.val)
    calc (1 - w) * Mn
        = (∑ b' : {b // b ≠ b0}, p b'.val) * Mn := by rw [Mix.sum_subtype_ne p b0]
      _ = ∑ b' : {b // b ≠ b0}, p b'.val * Mn := by rw [Finset.sum_mul]
      _ ≤ ∑ b' : {b // b ≠ b0}, p b'.val * S.V t b'.val := Finset.sum_le_sum (fun b' _ => hterm b')
  have hcol : ∑ b, p b * S.V t b - Mn ≤ E := herr
  have hineq : w * v0 + (1 - w) * Mn ≤ Mn + E := by
    have := hsum_split
    linarith
  have hprod : w * (v0 - Mn) ≤ E := by
    have h1 : w * v0 + (1 - w) * Mn - Mn = w * (v0 - Mn) := by ring
    linarith
  have hgap : ρ ≤ v0 - Mn := by linarith
  have hwρ : w * ρ ≤ E := by
    have : w * ρ ≤ w * (v0 - Mn) := mul_le_mul_of_nonneg_left hgap hw0
    linarith
  rw [le_div_iff₀ hρ]
  exact hwρ

end Eligibility



section RestrictHelpers
variable {X : Type*} [Fintype X] [DecidableEq X]

lemma sum_restrictNe_mul (p : Mix X) (x0 : X) (hw : p x0 < 1) (f : X → ℝ) :
    ∑ x' : {x // x ≠ x0}, (p.restrictNe x0 hw) x' * f x'.val
      = (∑ x, p x * f x - p x0 * f x0) / (1 - p x0) := by
  have hden : (1 - p x0) ≠ 0 := by linarith
  have hterm : ∀ x' : {x // x ≠ x0},
      (p.restrictNe x0 hw) x' * f x'.val = (p x'.val * f x'.val) / (1 - p x0) := by
    intro x'
    rw [Mix.restrictNe]
    ring
  calc ∑ x' : {x // x ≠ x0}, (p.restrictNe x0 hw) x' * f x'.val
      = ∑ x' : {x // x ≠ x0}, (p x'.val * f x'.val) / (1 - p x0) :=
          Finset.sum_congr rfl (fun x' _ => hterm x')
    _ = (∑ x' : {x // x ≠ x0}, p x'.val * f x'.val) / (1 - p x0) := by
          rw [Finset.sum_div]
    _ = (∑ x, p x * f x - p x0 * f x0) / (1 - p x0) := by
          have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun x => p x * f x) x0
          have hsub : ∑ x' : {x // x ≠ x0}, p x'.val * f x'.val
              = ∑ x, p x * f x - p x0 * f x0 := by linarith
          rw [hsub]

lemma sum_restrictNe_eq_div (p : Mix X) (x0 : X) (hw : p x0 < 1) (f : X → ℝ) :
    ∑ x' : {x // x ≠ x0}, (p.restrictNe x0 hw) x' * f x'.val
      = (∑ x' : {x // x ≠ x0}, p x'.val * f x'.val) / (1 - p x0) := by
  have hden : (1 - p x0) ≠ 0 := by linarith
  calc ∑ x' : {x // x ≠ x0}, (p.restrictNe x0 hw) x' * f x'.val
      = ∑ x' : {x // x ≠ x0}, (p x'.val * f x'.val) / (1 - p x0) := by
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          rw [Mix.restrictNe]; ring
    _ = _ := by rw [Finset.sum_div]

end RestrictHelpers

section SubPayoff
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {u : A → B → ℝ}

lemma abs_submatrix_payoff_right [DecidableEq A] (a0 : A) (p : Mix {a // a ≠ a0}) (b : B) :
    |payoff (fun (a : {a // a ≠ a0}) (b : B) => u a.val b) p (Mix.pure b)|
      ≤ entryBound u := by
  rw [payoff_pure_right]
  calc |∑ a' : {a // a ≠ a0}, p a' * u a'.val b|
      ≤ ∑ a' : {a // a ≠ a0}, |p a' * u a'.val b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a' : {a // a ≠ a0}, p a' * |u a'.val b| := by
        refine Finset.sum_congr rfl (fun a' _ => ?_)
        rw [abs_mul, abs_of_nonneg (p.nonneg a')]
    _ ≤ ∑ a' : {a // a ≠ a0}, p a' * entryBound u := by
        refine Finset.sum_le_sum (fun a' _ => ?_)
        exact mul_le_mul_of_nonneg_left (abs_u_le_entryBound u a'.val b) (p.nonneg a')
    _ = (∑ a' : {a // a ≠ a0}, p a') * entryBound u := by rw [Finset.sum_mul]
    _ = entryBound u := by rw [p.sum_one, one_mul]

lemma colErr_le_of_abs_perturb (S : ApproxSystem u) (t : ℕ) (V' : B → ℝ) (D : B → ℝ)
    {K E : ℝ} (hK : 0 ≤ K) (hD : ∀ b, |D b| ≤ K)
    (hV : ∀ b, S.V t b = V' b + D b)
    (hcol : colErr S t ≤ E) :
    (∑ b, S.β t b * V' b) - vecMin V' ≤ E + 2 * K := by
  classical
  let p := S.β t
  have hβ := p.sum_one
  have hβ0 : ∀ b, 0 ≤ p b := p.nonneg
  have havg : ∑ b, p b * S.V t b
      = ∑ b, p b * V' b + ∑ b, p b * D b := by
    calc ∑ b, p b * S.V t b
        = ∑ b, (p b * V' b + p b * D b) := by
            apply Finset.sum_congr rfl
            intro b _
            rw [hV b]
            ring
      _ = ∑ b, p b * V' b + ∑ b, p b * D b := Finset.sum_add_distrib
  have hDavg : |∑ b, p b * D b| ≤ K := by
    calc |∑ b, p b * D b| ≤ ∑ b, |p b * D b| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b, p b * |D b| := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [abs_mul, abs_of_nonneg (hβ0 b)]
      _ ≤ ∑ b, p b * K := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          exact mul_le_mul_of_nonneg_left (hD b) (hβ0 b)
      _ = (∑ b, p b) * K := by rw [Finset.sum_mul]
      _ = K := by rw [hβ, one_mul]
  have hmin : vecMin (fun b => V' b + D b) ≤ vecMin V' + K := by
    obtain ⟨b0, hb0⟩ := exists_vecMin V'
    calc vecMin (fun b => V' b + D b) ≤ V' b0 + D b0 := vecMin_le _ b0
      _ ≤ V' b0 + K := by
          have := (abs_le.mp (hD b0)).2
          linarith
      _ = vecMin V' + K := by rw [hb0]
  have hcol' := hcol
  unfold colErr at hcol'
  have hminS : vecMin (S.V t) = vecMin (fun b => V' b + D b) := by
    congr 1; funext b; exact hV b
  have hmain : ∑ b, p b * V' b + ∑ b, p b * D b - vecMin (fun b => V' b + D b) ≤ E := by
    rw [← havg, ← hminS]; exact hcol'
  have hlower : -K ≤ ∑ b, p b * D b := (abs_le.mp hDavg).1
  have hupper : ∑ b, p b * D b ≤ K := (abs_le.mp hDavg).2
  have hmin' : vecMin (fun b => V' b + D b) ≤ vecMin V' + K := hmin
  linarith

end SubPayoff



section RowDeletion
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {u : A → B → ℝ}

lemma row_deleted_system [DecidableEq A] (S : ApproxSystem u) (a0 : A)
    [Nonempty {a // a ≠ a0}] (h T : ℕ) {ρ wmax E : ℝ}
    (hρ : 0 < ρ) (hw_half : wmax ≤ 1 / 2) (hwmax0 : 0 ≤ wmax) (hE_nonneg : 0 ≤ E)
    (hinel : ∀ τ : ℕ, τ ≤ T → S.U (h + τ) a0 < vecMax (S.U (h + τ)) - ρ)
    (hw : ∀ τ : ℕ, τ < T → S.α (h + τ) a0 ≤ wmax)
    (hE : ∀ τ : ℕ, τ < T → rowErr S (h + τ) ≤ E ∧ colErr S (h + τ) ≤ E) :
    ∃ S' : ApproxSystem (fun (a : {a // a ≠ a0}) (b : B) => u a.val b),
      (∀ τ < T, rowErr S' τ ≤ 2 * E ∧
        colErr S' τ ≤ E + 4 * entryBound u * ((T : ℝ) * wmax)) ∧
      (gapAt S (h + T) - gapAt S h ≤
        gapAt S' T + 2 * entryBound u * ((T : ℝ) * wmax)) := by
  classical
  let M := entryBound u
  have hM : 0 ≤ M := entryBound_nonneg u
  let uRow : {a // a ≠ a0} → B → ℝ := fun a b => u a.val b
  let aDef : {a // a ≠ a0} := Classical.arbitrary _
  let w : ℕ → ℝ := fun τ => S.α (h + τ) a0
  have hw_nonneg : ∀ τ, 0 ≤ w τ := fun τ => (S.α (h + τ)).nonneg a0
  have hw_lt : ∀ τ, τ < T → w τ < 1 := by
    intro τ hτ; have := hw τ hτ; linarith
  let α' : ℕ → Mix {a // a ≠ a0} := fun τ =>
    if hlt : w τ < 1 then Mix.restrictNe (S.α (h + τ)) a0 hlt else Mix.pure aDef
  have hα' : ∀ τ (hτ : τ < T), α' τ = Mix.restrictNe (S.α (h + τ)) a0 (hw_lt τ hτ) := by
    intro τ hτ
    dsimp [α']
    rw [dif_pos (hw_lt τ hτ)]
  let β' : ℕ → Mix B := fun τ => S.β (h + τ)
  let U' : ℕ → {a // a ≠ a0} → ℝ := fun τ a' =>
    S.U (h + τ) a'.val - vecMax (S.U h)
  let V' : ℕ → B → ℝ := fun τ b =>
    (S.V h b - vecMin (S.V h)) + ∑ i ∈ Finset.range τ, payoff uRow (α' i) (Mix.pure b)

  have hmaxU : ∀ τ, τ ≤ T → vecMax (U' τ) = vecMax (S.U (h + τ)) - vecMax (S.U h) := by
    intro τ hτ
    apply le_antisymm
    · apply vecMax_le
      intro a'
      dsimp [U']
      have := le_vecMax (S.U (h + τ)) a'.val
      linarith
    · obtain ⟨aStar, haStar⟩ := exists_vecMax (S.U (h + τ))
      have hne : aStar ≠ a0 := by
        intro heq
        have h0 := hinel τ hτ
        rw [haStar] at h0
        subst heq
        linarith
      have hz : U' τ ⟨aStar, hne⟩ = vecMax (S.U (h + τ)) - vecMax (S.U h) := by
        dsimp [U']; rw [haStar]
      rw [← hz]
      exact le_vecMax (U' τ) ⟨aStar, hne⟩

  let S' : ApproxSystem uRow :=
    { U := U'
      V := V'
      α := α'
      β := β'
      U0_nonpos := by
        intro a'
        dsimp [U']
        have := le_vecMax (S.U h) a'.val
        linarith
      V0_nonneg := by
        intro b
        dsimp [V']
        have := vecMin_le (S.V h) b
        simp only [Finset.sum_range_zero, add_zero]
        linarith
      U0_max := by
        rw [hmaxU 0 (Nat.zero_le T)]
        ring
      V0_min := by
        have hfun : V' 0 = fun b => S.V h b - vecMin (S.V h) := by
          funext b; simp [V']
        rw [hfun, vecMin_sub_const]
        ring
      U_step := by
        intro τ a'
        dsimp [U']
        have hpay : payoff uRow (Mix.pure a') (β' τ)
            = payoff u (Mix.pure a'.val) (S.β (h + τ)) := by
          rw [payoff_pure_left, payoff_pure_left]
        have hidx : h + (τ + 1) = (h + τ) + 1 := by omega
        rw [hidx, S.U_step (h + τ) a'.val, hpay]
        ring
      V_step := by
        intro τ b
        dsimp [V']
        rw [Finset.sum_range_succ]
        ring }

  have hrow' : ∀ τ, τ < T → rowErr S' τ ≤ 2 * E := by
    intro τ hτ
    have hw_le : w τ ≤ wmax := hw τ hτ
    have hw1 : w τ < 1 := by linarith
    have hden : 0 < 1 - w τ := by linarith
    have hαeq : α' τ = Mix.restrictNe (S.α (h + τ)) a0 hw1 := hα' τ hτ
    have hsum_alpha : ∑ a' : {a // a ≠ a0}, α' τ a' * U' τ a' =
        (∑ a' : {a // a ≠ a0}, (Mix.restrictNe (S.α (h + τ)) a0 hw1) a' *
          S.U (h + τ) a'.val) - vecMax (S.U h) := by
      have h1 : ∑ a' : {a // a ≠ a0}, α' τ a' * U' τ a' =
          ∑ a' : {a // a ≠ a0}, (α' τ a' * S.U (h + τ) a'.val -
              α' τ a' * vecMax (S.U h)) := by
        apply Finset.sum_congr rfl
        intro a' _
        dsimp [U']
        ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, (α' τ).sum_one, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro a' _
      rw [hαeq]
    have hsplit := Fintype.sum_eq_add_sum_subtype_ne
      (fun a : A => S.α (h + τ) a * S.U (h + τ) a) a0
    have hrestrict := sum_restrictNe_eq_div (S.α (h + τ)) a0 hw1
      (fun a => S.U (h + τ) a)
    have hSavg : ∑ a' : {a // a ≠ a0}, α' τ a' * U' τ a' =
        ((∑ a, S.α (h + τ) a * S.U (h + τ) a) -
          w τ * S.U (h + τ) a0) / (1 - w τ) - vecMax (S.U h) := by
      rw [hsum_alpha, hrestrict, hsplit]
      have hden : (1 - w τ) ≠ 0 := by linarith
      dsimp [w]
      field_simp [hden]
      ring
    have herr := (hE τ hτ).1
    unfold rowErr at herr ⊢
    rw [hmaxU τ (Nat.le_of_lt hτ), hSavg]
    have hsum_le : vecMax (S.U (h + τ)) - E ≤
        ∑ a, S.α (h + τ) a * S.U (h + τ) a := by linarith
    have hu0_lt : S.U (h + τ) a0 < vecMax (S.U (h + τ)) := by
      have := hinel τ (Nat.le_of_lt hτ); linarith
    have hdiv : ((∑ a, S.α (h + τ) a * S.U (h + τ) a) -
          w τ * S.U (h + τ) a0) / (1 - w τ) ≥
        vecMax (S.U (h + τ)) - E / (1 - w τ) := by
      rw [ge_iff_le, le_div_iff₀ hden]
      have hmul : (vecMax (S.U (h + τ)) - E / (1 - w τ)) * (1 - w τ)
          = vecMax (S.U (h + τ)) * (1 - w τ) - E := by
        field_simp [show (1 - w τ) ≠ 0 by linarith]
      rw [hmul]
      have hwu : w τ * S.U (h + τ) a0 ≤ w τ * vecMax (S.U (h + τ)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hu0_lt) (hw_nonneg τ)
      have hexp : vecMax (S.U (h + τ)) * (1 - w τ) - E
          = vecMax (S.U (h + τ)) - E - w τ * vecMax (S.U (h + τ)) := by ring
      rw [hexp]
      linarith
    have hEdiv : E / (1 - w τ) ≤ 2 * E := by
      rw [div_le_iff₀ hden]
      nlinarith
    linarith

  let D : ℕ → B → ℝ := fun τ b => ∑ i ∈ Finset.range τ,
    w i * (u a0 b - payoff uRow (α' i) (Mix.pure b))
  have hDrel : ∀ τ, τ ≤ T → ∀ b, S.V (h + τ) b - vecMin (S.V h) = V' τ b + D τ b := by
    intro τ hτ b
    dsimp [V', D]
    have hVsum : S.V (h + τ) b = S.V h b + ∑ i ∈ Finset.range τ,
        payoff u (S.α (h + i)) (Mix.pure b) := by
      induction τ with
      | zero => simp
      | succ τ ih =>
          have hstep := S.V_step (h + τ) b
          calc S.V (h + (τ + 1)) b
              = S.V ((h + τ) + 1) b := by rw [show h + (τ + 1) = (h + τ) + 1 by omega]
            _ = S.V (h + τ) b + payoff u (S.α (h + τ)) (Mix.pure b) := hstep
            _ = S.V h b + (∑ i ∈ Finset.range τ, payoff u (S.α (h + i)) (Mix.pure b)) +
                  payoff u (S.α (h + τ)) (Mix.pure b) := by
                  rw [ih (Nat.le_of_succ_le hτ)]
            _ = S.V h b + ∑ i ∈ Finset.range (τ + 1), payoff u (S.α (h + i)) (Mix.pure b) := by
                  rw [Finset.sum_range_succ]
                  ring
    rw [hVsum]
    have hterm : ∀ i ∈ Finset.range τ,
        payoff u (S.α (h + i)) (Mix.pure b) =
          payoff uRow (α' i) (Mix.pure b) +
            w i * (u a0 b - payoff uRow (α' i) (Mix.pure b)) := by
      intro i hi
      have hiT : i < T := lt_of_lt_of_le (Finset.mem_range.mp hi) hτ
      have hw1 := hw_lt i hiT
      have hsplit_i := Fintype.sum_eq_add_sum_subtype_ne
        (fun a : A => S.α (h + i) a * u a b) a0
      have hαeq : α' i = Mix.restrictNe (S.α (h + i)) a0 hw1 := hα' i hiT
      have hq : payoff uRow (α' i) (Mix.pure b) =
          (∑ a' : {a // a ≠ a0}, S.α (h + i) a'.val * u a'.val b) / (1 - w i) := by
        rw [hαeq, payoff_pure_right]
        exact sum_restrictNe_eq_div (S.α (h + i)) a0 hw1 (fun a => u a b)
      have hp : payoff u (S.α (h + i)) (Mix.pure b) =
          ∑ a, S.α (h + i) a * u a b := payoff_pure_right _ _ _
      have hden : (1 - w i) ≠ 0 := by linarith
      rw [hp, hsplit_i, hq]
      change S.α (h + i) a0 * u a0 b +
          ∑ a' : {a // a ≠ a0}, S.α (h + i) a'.val * u a'.val b =
        (∑ a' : {a // a ≠ a0}, S.α (h + i) a'.val * u a'.val b) / (1 - S.α (h + i) a0) +
          S.α (h + i) a0 * (u a0 b -
            (∑ a' : {a // a ≠ a0}, S.α (h + i) a'.val * u a'.val b) / (1 - S.α (h + i) a0))
      have hden' : (1 - (S.α (h + i)).prob a0) ≠ 0 := by
        dsimp [w] at hden; exact hden
      field_simp [hden']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    ring
  have hDb : ∀ τ, τ ≤ T → ∀ b, |D τ b| ≤ 2 * M * ((T : ℝ) * wmax) := by
    intro τ hτ b
    have hterm : ∀ i ∈ Finset.range τ,
        |w i * (u a0 b - payoff uRow (α' i) (Mix.pure b))| ≤ 2 * M * wmax := by
      intro i hi
      have hiT : i < T := lt_of_lt_of_le (Finset.mem_range.mp hi) hτ
      have hwi0 : 0 ≤ w i := hw_nonneg i
      have hwi_le : w i ≤ wmax := hw i hiT
      have hu_abs : |u a0 b| ≤ M := abs_u_le_entryBound u a0 b
      have hq_abs : |payoff uRow (α' i) (Mix.pure b)| ≤ M :=
        abs_submatrix_payoff_right a0 (α' i) b
      have hdiff : |u a0 b - payoff uRow (α' i) (Mix.pure b)| ≤ 2 * M := by
        calc |u a0 b - payoff uRow (α' i) (Mix.pure b)|
            ≤ |u a0 b| + |payoff uRow (α' i) (Mix.pure b)| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      rw [abs_mul, abs_of_nonneg hwi0]
      calc w i * |u a0 b - payoff uRow (α' i) (Mix.pure b)|
          ≤ w i * (2 * M) := mul_le_mul_of_nonneg_left hdiff hwi0
        _ = (2 * M) * w i := by ring
        _ ≤ (2 * M) * wmax := by
            exact mul_le_mul_of_nonneg_left hwi_le (by linarith)
    calc |D τ b| ≤ ∑ i ∈ Finset.range τ,
          |w i * (u a0 b - payoff uRow (α' i) (Mix.pure b))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range τ, (2 * M * wmax) := Finset.sum_le_sum hterm
      _ = (τ : ℝ) * (2 * M * wmax) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (2 * M * wmax) := by
          have hτR : (τ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hτ
          exact mul_le_mul_of_nonneg_right hτR (mul_nonneg (by linarith) hwmax0)
      _ = 2 * M * ((T : ℝ) * wmax) := by ring
  have hK : 0 ≤ 2 * M * ((T : ℝ) * wmax) := by
    apply mul_nonneg (by linarith)
    apply mul_nonneg (Nat.cast_nonneg T) hwmax0
  have hcol' : ∀ τ, τ < T → colErr S' τ ≤ E + 4 * M * ((T : ℝ) * wmax) := by
    intro τ hτ
    have hτle : τ ≤ T := Nat.le_of_lt hτ
    have hDabs := hDb τ hτle
    have hcolS := (hE τ hτ).2
    let c := vecMin (S.V h)
    have hVc : ∀ b, S.V (h + τ) b = (V' τ b + c) + D τ b := by
      intro b
      have := hDrel τ hτle b
      linarith
    have hres := colErr_le_of_abs_perturb S (h + τ) (fun b => V' τ b + c) (D τ)
      hK hDabs hVc hcolS
    have hsum_shift : ∑ b, S.β (h + τ) b * (V' τ b + c) =
        ∑ b, S.β (h + τ) b * V' τ b + c := by
      calc ∑ b, S.β (h + τ) b * (V' τ b + c)
          = ∑ b, (S.β (h + τ) b * V' τ b + S.β (h + τ) b * c) := by
              apply Finset.sum_congr rfl; intro b _; ring
        _ = ∑ b, S.β (h + τ) b * V' τ b +
              ∑ b, S.β (h + τ) b * c := Finset.sum_add_distrib
        _ = ∑ b, S.β (h + τ) b * V' τ b + c := by
              rw [← Finset.sum_mul, (S.β (h + τ)).sum_one, one_mul]
    have hmin_shift : vecMin (fun b => V' τ b + c) = vecMin (V' τ) + c :=
      vecMin_add_const (V' τ) c
    rw [hsum_shift, hmin_shift] at hres
    have hres' : (∑ b, S.β (h + τ) b * V' τ b) - vecMin (V' τ) ≤
        E + 2 * (2 * M * ((T : ℝ) * wmax)) := by linarith
    have hfin : E + 2 * (2 * M * ((T : ℝ) * wmax)) =
        E + 4 * M * ((T : ℝ) * wmax) := by ring
    rw [hfin] at hres'
    simpa [colErr, S', β'] using hres'
  have hgap : gapAt S (h + T) - gapAt S h ≤
      gapAt S' T + 2 * M * ((T : ℝ) * wmax) := by
    have hmaxT := hmaxU T (Nat.le_refl T)
    have hDrelT := hDrel T (Nat.le_refl T)
    have hDabsT := hDb T (Nat.le_refl T)
    let Vbar : B → ℝ := fun b => S.V (h + T) b - vecMin (S.V h)
    have hminVbar : vecMin Vbar = vecMin (S.V (h + T)) - vecMin (S.V h) := by
      dsimp [Vbar]
      exact vecMin_sub_const (S.V (h + T)) (vecMin (S.V h))
    have hminV'le : vecMin (V' T) ≤ vecMin Vbar + 2 * M * ((T : ℝ) * wmax) := by
      obtain ⟨b0, hb0⟩ := exists_vecMin Vbar
      have hrel := hDrelT b0
      have hDbd := (abs_le.mp (hDabsT b0)).1
      have hv : V' T b0 ≤ vecMin Vbar + 2 * M * ((T : ℝ) * wmax) := by
        have h1 : V' T b0 = Vbar b0 - D T b0 := by linarith
        rw [h1, hb0]
        linarith
      exact le_trans (vecMin_le (V' T) b0) hv
    have hgapS : gapAt S (h + T) - gapAt S h = vecMax (U' T) - vecMin Vbar := by
      unfold gapAt
      rw [hmaxT]
      dsimp [Vbar]
      rw [hminVbar]
      ring
    rw [hgapS]
    have hgap' : gapAt S' T = vecMax (U' T) - vecMin (V' T) := rfl
    rw [hgap']
    linarith
  refine ⟨S', ?_, hgap⟩
  intro τ hτ
  exact ⟨hrow' τ hτ, hcol' τ hτ⟩

end RowDeletion



section SubPayoff2
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {u : A → B → ℝ}

lemma rowErr_le_of_abs_perturb_const (S : ApproxSystem u) (t : ℕ)
    (U' : A → ℝ) (D : A → ℝ) (c : ℝ) {K E : ℝ}
    (hD : ∀ a, |D a| ≤ K)
    (hU : ∀ a, S.U t a = U' a + D a + c)
    (hrow : rowErr S t ≤ E) :
    vecMax U' - ∑ a, S.α t a * U' a ≤ E + 2 * K := by
  classical
  let p := S.α t
  have hβ := p.sum_one
  have hp0 : ∀ a, 0 ≤ p a := p.nonneg
  have hmax_upper : vecMax (fun a => U' a + D a) ≥ vecMax U' - K := by
    obtain ⟨a0, ha0⟩ := exists_vecMax U'
    calc vecMax U' - K = U' a0 - K := by rw [ha0]
      _ ≤ U' a0 + D a0 := by have := (abs_le.mp (hD a0)).1; linarith
      _ ≤ vecMax (fun a => U' a + D a) := le_vecMax _ a0
  have havg_lower : ∑ a, p a * (U' a + D a) - K ≤ ∑ a, p a * U' a := by
    have h1 : ∑ a, p a * (U' a + D a) = ∑ a, p a * U' a + ∑ a, p a * D a := by
      calc ∑ a, p a * (U' a + D a) = ∑ a, (p a * U' a + p a * D a) := by
            apply Finset.sum_congr rfl; intro a _; ring
        _ = ∑ a, p a * U' a + ∑ a, p a * D a := Finset.sum_add_distrib
    have hbound : |∑ a, p a * D a| ≤ K := by
      calc |∑ a, p a * D a| ≤ ∑ a, |p a * D a| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a, p a * |D a| := by
            apply Finset.sum_congr rfl; intro a _; rw [abs_mul, abs_of_nonneg (hp0 a)]
        _ ≤ ∑ a, p a * K := by
            apply Finset.sum_le_sum; intro a _
            exact mul_le_mul_of_nonneg_left (hD a) (hp0 a)
        _ = (∑ a, p a) * K := by rw [Finset.sum_mul]
        _ = K := by rw [hβ, one_mul]
    have hDle : ∑ a, p a * D a ≤ K := (abs_le.mp hbound).2
    linarith
  have hrow' : vecMax (S.U t) - ∑ a, p a * S.U t a ≤ E := hrow
  have hmaxS : vecMax (S.U t) = vecMax (fun a => U' a + D a) + c := by
    have hfun : S.U t = fun a => (fun a => U' a + D a) a + c := by
      funext a; rw [hU a]
    rw [hfun, vecMax_add_const]
  have hsumS : ∑ a, p a * S.U t a = ∑ a, p a * (U' a + D a) + c := by
    have hfun : S.U t = fun a => (U' a + D a) + c := by
      funext a; rw [hU a]
    calc ∑ a, p a * S.U t a = ∑ a, p a * ((U' a + D a) + c) := by rw [hfun]
      _ = ∑ a, (p a * (U' a + D a) + p a * c) := by
            apply Finset.sum_congr rfl; intro a _; ring
      _ = (∑ a, p a * (U' a + D a)) + (∑ a, p a) * c := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ a, p a * (U' a + D a)) + c := by rw [hβ, one_mul]
  rw [hmaxS, hsumS] at hrow'
  have hsum_lower := havg_lower
  have hmax_lower := hmax_upper
  linarith

lemma abs_submatrix_payoff_left [DecidableEq B] (b0 : B) (a : A)
    (q : Mix {b // b ≠ b0}) :
    |payoff (fun (a : A) (b : {b // b ≠ b0}) => u a b.val) (Mix.pure a) q| ≤ entryBound u := by
  rw [payoff_pure_left]
  calc |∑ b' : {b // b ≠ b0}, q b' * u a b'.val|
      ≤ ∑ b' : {b // b ≠ b0}, |q b' * u a b'.val| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b' : {b // b ≠ b0}, q b' * |u a b'.val| := by
        refine Finset.sum_congr rfl (fun b' _ => ?_)
        rw [abs_mul, abs_of_nonneg (q.nonneg b')]
    _ ≤ ∑ b' : {b // b ≠ b0}, q b' * entryBound u := by
        refine Finset.sum_le_sum (fun b' _ => ?_)
        exact mul_le_mul_of_nonneg_left (abs_u_le_entryBound u a b'.val) (q.nonneg b')
    _ = (∑ b' : {b // b ≠ b0}, q b') * entryBound u := by rw [Finset.sum_mul]
    _ = entryBound u := by rw [q.sum_one, one_mul]

end SubPayoff2



section ColDeletion
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {u : A → B → ℝ}

lemma col_deleted_system [DecidableEq B] (S : ApproxSystem u) (b0 : B)
    [Nonempty {b // b ≠ b0}] (h T : ℕ) {ρ wmax E : ℝ}
    (hρ : 0 < ρ) (hw_half : wmax ≤ 1 / 2) (hwmax0 : 0 ≤ wmax) (hE_nonneg : 0 ≤ E)
    (hinel : ∀ τ : ℕ, τ ≤ T → vecMin (S.V (h + τ)) + ρ < S.V (h + τ) b0)
    (hw : ∀ τ : ℕ, τ < T → S.β (h + τ) b0 ≤ wmax)
    (hE : ∀ τ : ℕ, τ < T → rowErr S (h + τ) ≤ E ∧ colErr S (h + τ) ≤ E) :
    ∃ S' : ApproxSystem (fun (a : A) (b : {b // b ≠ b0}) => u a b.val),
      (∀ τ < T, rowErr S' τ ≤ E + 4 * entryBound u * ((T : ℝ) * wmax) ∧
        colErr S' τ ≤ 2 * E) ∧
      (gapAt S (h + T) - gapAt S h ≤
        gapAt S' T + 2 * entryBound u * ((T : ℝ) * wmax)) := by
  classical
  let M := entryBound u
  have hM : 0 ≤ M := entryBound_nonneg u
  let uCol : A → {b // b ≠ b0} → ℝ := fun a b => u a b.val
  let bDef : {b // b ≠ b0} := Classical.arbitrary _
  let w : ℕ → ℝ := fun τ => S.β (h + τ) b0
  have hw_nonneg : ∀ τ, 0 ≤ w τ := fun τ => (S.β (h + τ)).nonneg b0
  have hw_lt : ∀ τ, τ < T → w τ < 1 := by
    intro τ hτ; have := hw τ hτ; linarith
  let β' : ℕ → Mix {b // b ≠ b0} := fun τ =>
    if hlt : w τ < 1 then Mix.restrictNe (S.β (h + τ)) b0 hlt else Mix.pure bDef
  have hβ' : ∀ τ (hτ : τ < T), β' τ = Mix.restrictNe (S.β (h + τ)) b0 (hw_lt τ hτ) := by
    intro τ hτ
    dsimp [β']
    rw [dif_pos (hw_lt τ hτ)]
  let α' : ℕ → Mix A := fun τ => S.α (h + τ)
  let V' : ℕ → {b // b ≠ b0} → ℝ := fun τ b' =>
    S.V (h + τ) b'.val - vecMin (S.V h)
  let U' : ℕ → A → ℝ := fun τ a =>
    (S.U h a - vecMax (S.U h)) + ∑ i ∈ Finset.range τ, payoff uCol (Mix.pure a) (β' i)

  have hminV : ∀ τ, τ ≤ T → vecMin (V' τ) = vecMin (S.V (h + τ)) - vecMin (S.V h) := by
    intro τ hτ
    apply le_antisymm
    · obtain ⟨bStar, hbStar⟩ := exists_vecMin (S.V (h + τ))
      have hne : bStar ≠ b0 := by
        intro heq
        have h0 := hinel τ hτ
        rw [hbStar] at h0
        subst heq
        linarith
      have hz : V' τ ⟨bStar, hne⟩ = vecMin (S.V (h + τ)) - vecMin (S.V h) := by
        dsimp [V']; rw [hbStar]
      calc vecMin (V' τ) ≤ V' τ ⟨bStar, hne⟩ := vecMin_le (V' τ) ⟨bStar, hne⟩
        _ = vecMin (S.V (h + τ)) - vecMin (S.V h) := hz
    · apply le_vecMin
      intro b'
      dsimp [V']
      have := vecMin_le (S.V (h + τ)) b'.val
      linarith

  let S' : ApproxSystem uCol :=
    { U := U'
      V := V'
      α := α'
      β := β'
      U0_nonpos := by
        intro a
        dsimp [U']
        have := le_vecMax (S.U h) a
        simp only [Finset.sum_range_zero, add_zero]
        linarith
      V0_nonneg := by
        intro b'
        dsimp [V']
        have := vecMin_le (S.V h) b'.val
        linarith
      U0_max := by
        have hfun : U' 0 = fun a => S.U h a - vecMax (S.U h) := by
          funext a; simp [U']
        rw [hfun, vecMax_sub_const]
        ring
      V0_min := by
        apply le_antisymm
        · obtain ⟨bStar, hbStar⟩ := exists_vecMin (S.V h)
          have hne : bStar ≠ b0 := by
            intro heq
            have h0 : vecMin (S.V h) + ρ < S.V h b0 := by
              simpa using hinel 0 (Nat.zero_le T)
            rw [hbStar] at h0
            subst heq
            linarith
          have hz : V' 0 ⟨bStar, hne⟩ = 0 := by
            dsimp [V']; rw [hbStar]; ring
          calc vecMin (V' 0) ≤ V' 0 ⟨bStar, hne⟩ := vecMin_le (V' 0) ⟨bStar, hne⟩
            _ = 0 := hz
        · apply le_vecMin
          intro b'
          dsimp [V']
          have := vecMin_le (S.V h) b'.val
          linarith
      U_step := by
        intro τ a
        dsimp [U']
        rw [Finset.sum_range_succ]
        ring
      V_step := by
        intro τ b'
        dsimp [V']
        have hpay : payoff u (S.α (h + τ)) (Mix.pure b'.val)
            = payoff uCol (α' τ) (Mix.pure b') := by
          rw [payoff_pure_right, payoff_pure_right]
        have hidx : h + (τ + 1) = (h + τ) + 1 := by omega
        rw [hidx, S.V_step (h + τ) b'.val, hpay]
        ring }

  have hcol' : ∀ τ, τ < T → colErr S' τ ≤ 2 * E := by
    intro τ hτ
    have hτle : τ ≤ T := Nat.le_of_lt hτ
    have hw_le : w τ ≤ wmax := hw τ hτ
    have hw1 : w τ < 1 := by linarith
    have hden : 0 < 1 - w τ := by linarith
    have hβeq : β' τ = Mix.restrictNe (S.β (h + τ)) b0 hw1 := hβ' τ hτ
    have hsum_beta : ∑ b' : {b // b ≠ b0}, β' τ b' * V' τ b' =
        (∑ b' : {b // b ≠ b0}, (Mix.restrictNe (S.β (h + τ)) b0 hw1) b' *
          S.V (h + τ) b'.val) - vecMin (S.V h) := by
      have h1 : ∑ b' : {b // b ≠ b0}, β' τ b' * V' τ b' =
          ∑ b' : {b // b ≠ b0}, (β' τ b' * S.V (h + τ) b'.val -
              β' τ b' * vecMin (S.V h)) := by
        apply Finset.sum_congr rfl; intro b' _; dsimp [V']; ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, (β' τ).sum_one, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro b' _
      rw [hβeq]
    have hsplit := Fintype.sum_eq_add_sum_subtype_ne
      (fun b : B => S.β (h + τ) b * S.V (h + τ) b) b0
    have hrestrict := sum_restrictNe_eq_div (S.β (h + τ)) b0 hw1
      (fun b => S.V (h + τ) b)
    have hSavg : ∑ b' : {b // b ≠ b0}, β' τ b' * V' τ b' =
        ((∑ b, S.β (h + τ) b * S.V (h + τ) b) -
          w τ * S.V (h + τ) b0) / (1 - w τ) - vecMin (S.V h) := by
      rw [hsum_beta, hrestrict, hsplit]
      have hden' : (1 - w τ) ≠ 0 := by linarith
      dsimp [w]
      field_simp [hden']
      ring
    have herr := (hE τ hτ).2
    unfold colErr at herr ⊢
    rw [hminV τ hτle, hSavg]
    have hsum_le : ∑ b, S.β (h + τ) b * S.V (h + τ) b ≤
        vecMin (S.V (h + τ)) + E := by linarith
    have hb0_gt : vecMin (S.V (h + τ)) + ρ < S.V (h + τ) b0 := hinel τ hτle
    have hnum_le : (∑ b, S.β (h + τ) b * S.V (h + τ) b) -
          w τ * S.V (h + τ) b0 ≤
        (vecMin (S.V (h + τ)) + E) - w τ * S.V (h + τ) b0 := by linarith
    have hdiv_le : ((∑ b, S.β (h + τ) b * S.V (h + τ) b) -
          w τ * S.V (h + τ) b0) / (1 - w τ) ≤
        vecMin (S.V (h + τ)) + 2 * E := by
      rw [div_le_iff₀ hden]
      have hbound : (∑ b, S.β (h + τ) b * S.V (h + τ) b) -
            w τ * S.V (h + τ) b0 ≤
          (1 - w τ) * vecMin (S.V (h + τ)) + E := by
        have htmp : w τ * vecMin (S.V (h + τ)) ≤ w τ * S.V (h + τ) b0 := by
          apply mul_le_mul_of_nonneg_left (le_of_lt (by linarith)) (hw_nonneg τ)
        nlinarith
      have h2 : (vecMin (S.V (h + τ)) + 2 * E) * (1 - w τ) =
          (1 - w τ) * vecMin (S.V (h + τ)) + 2 * E * (1 - w τ) := by ring
      rw [h2]
      have h3 : 2 * E * (1 - w τ) ≥ E := by nlinarith
      linarith
    linarith

  let D : ℕ → A → ℝ := fun τ a => ∑ i ∈ Finset.range τ,
    w i * (u a b0 - payoff uCol (Mix.pure a) (β' i))
  have hDrel : ∀ τ, τ ≤ T → ∀ a, S.U (h + τ) a - vecMax (S.U h) = U' τ a + D τ a := by
    intro τ hτ a
    dsimp [U', D]
    have hUsum : S.U (h + τ) a = S.U h a + ∑ i ∈ Finset.range τ,
        payoff u (Mix.pure a) (S.β (h + i)) := by
      induction τ with
      | zero => simp
      | succ τ ih =>
          have hstep := S.U_step (h + τ) a
          calc S.U (h + (τ + 1)) a
              = S.U ((h + τ) + 1) a := by rw [show h + (τ + 1) = (h + τ) + 1 by omega]
            _ = S.U (h + τ) a + payoff u (Mix.pure a) (S.β (h + τ)) := hstep
            _ = S.U h a + (∑ i ∈ Finset.range τ, payoff u (Mix.pure a) (S.β (h + i))) +
                  payoff u (Mix.pure a) (S.β (h + τ)) := by
                  rw [ih (Nat.le_of_succ_le hτ)]
            _ = S.U h a + ∑ i ∈ Finset.range (τ + 1), payoff u (Mix.pure a) (S.β (h + i)) := by
                  rw [Finset.sum_range_succ]; ring
    rw [hUsum]
    have hterm : ∀ i ∈ Finset.range τ,
        payoff u (Mix.pure a) (S.β (h + i)) =
          payoff uCol (Mix.pure a) (β' i) +
            w i * (u a b0 - payoff uCol (Mix.pure a) (β' i)) := by
      intro i hi
      have hiT : i < T := lt_of_lt_of_le (Finset.mem_range.mp hi) hτ
      have hw1 := hw_lt i hiT
      have hsplit_i := Fintype.sum_eq_add_sum_subtype_ne
        (fun b : B => S.β (h + i) b * u a b) b0
      have hβeq : β' i = Mix.restrictNe (S.β (h + i)) b0 hw1 := hβ' i hiT
      have hq : payoff uCol (Mix.pure a) (β' i) =
          (∑ b' : {b // b ≠ b0}, S.β (h + i) b'.val * u a b'.val) / (1 - w i) := by
        rw [hβeq, payoff_pure_left]
        exact sum_restrictNe_eq_div (S.β (h + i)) b0 hw1 (fun b => u a b)
      have hp : payoff u (Mix.pure a) (S.β (h + i)) =
          ∑ b, S.β (h + i) b * u a b := payoff_pure_left _ _ _
      have hden : (1 - w i) ≠ 0 := by linarith
      rw [hp, hsplit_i, hq]
      change S.β (h + i) b0 * u a b0 +
          ∑ b' : {b // b ≠ b0}, S.β (h + i) b'.val * u a b'.val =
        (∑ b' : {b // b ≠ b0}, S.β (h + i) b'.val * u a b'.val) / (1 - S.β (h + i) b0) +
          S.β (h + i) b0 * (u a b0 -
            (∑ b' : {b // b ≠ b0}, S.β (h + i) b'.val * u a b'.val) / (1 - S.β (h + i) b0))
      have hden' : (1 - S.β (h + i) b0) ≠ 0 := by
        dsimp [w] at hden; exact hden
      field_simp [hden']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    ring
  have hDb : ∀ τ, τ ≤ T → ∀ a, |D τ a| ≤ 2 * M * ((T : ℝ) * wmax) := by
    intro τ hτ a
    have hterm : ∀ i ∈ Finset.range τ,
        |w i * (u a b0 - payoff uCol (Mix.pure a) (β' i))| ≤ 2 * M * wmax := by
      intro i hi
      have hiT : i < T := lt_of_lt_of_le (Finset.mem_range.mp hi) hτ
      have hwi0 : 0 ≤ w i := hw_nonneg i
      have hwi_le : w i ≤ wmax := hw i hiT
      have hu_abs : |u a b0| ≤ M := abs_u_le_entryBound u a b0
      have hq_abs : |payoff uCol (Mix.pure a) (β' i)| ≤ M :=
        abs_submatrix_payoff_left b0 a (β' i)
      have hdiff : |u a b0 - payoff uCol (Mix.pure a) (β' i)| ≤ 2 * M := by
        calc |u a b0 - payoff uCol (Mix.pure a) (β' i)|
            ≤ |u a b0| + |payoff uCol (Mix.pure a) (β' i)| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      rw [abs_mul, abs_of_nonneg hwi0]
      calc w i * |u a b0 - payoff uCol (Mix.pure a) (β' i)|
          ≤ w i * (2 * M) := mul_le_mul_of_nonneg_left hdiff hwi0
        _ = (2 * M) * w i := by ring
        _ ≤ (2 * M) * wmax := mul_le_mul_of_nonneg_left hwi_le (by linarith)
    calc |D τ a| ≤ ∑ i ∈ Finset.range τ,
          |w i * (u a b0 - payoff uCol (Mix.pure a) (β' i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range τ, (2 * M * wmax) := Finset.sum_le_sum hterm
      _ = (τ : ℝ) * (2 * M * wmax) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (2 * M * wmax) := by
          have hτR : (τ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hτ
          exact mul_le_mul_of_nonneg_right hτR (mul_nonneg (by linarith) hwmax0)
      _ = 2 * M * ((T : ℝ) * wmax) := by ring

  have hK : 0 ≤ 2 * M * ((T : ℝ) * wmax) := by
    apply mul_nonneg (by linarith)
    apply mul_nonneg (Nat.cast_nonneg T) hwmax0
  have hrow' : ∀ τ, τ < T → rowErr S' τ ≤ E + 4 * M * ((T : ℝ) * wmax) := by
    intro τ hτ
    have hτle : τ ≤ T := Nat.le_of_lt hτ
    have hDabs := hDb τ hτle
    have hrowS := (hE τ hτ).1
    let c := vecMax (S.U h)
    have hUc : ∀ a, S.U (h + τ) a = U' τ a + D τ a + c := by
      intro a
      have := hDrel τ hτle a
      linarith
    have hres := rowErr_le_of_abs_perturb_const S (h + τ) (U' τ) (D τ) c
      hDabs hUc hrowS
    have hfin : E + 2 * (2 * M * ((T : ℝ) * wmax)) =
        E + 4 * M * ((T : ℝ) * wmax) := by ring
    rw [hfin] at hres
    simpa [rowErr, S', α'] using hres

  have hgap : gapAt S (h + T) - gapAt S h ≤
      gapAt S' T + 2 * M * ((T : ℝ) * wmax) := by
    have hminT := hminV T (Nat.le_refl T)
    have hDrelT := hDrel T (Nat.le_refl T)
    have hDabsT := hDb T (Nat.le_refl T)
    have hmaxUbar_le : vecMax (fun a => S.U (h + T) a - vecMax (S.U h)) ≤
        vecMax (U' T) + 2 * M * ((T : ℝ) * wmax) := by
      apply vecMax_le
      intro a
      have h1 := hDrelT a
      have h2 := le_vecMax (U' T) a
      have h3 := (abs_le.mp (hDabsT a)).2
      linarith
    have hgapS : gapAt S (h + T) - gapAt S h =
        vecMax (fun a => S.U (h + T) a - vecMax (S.U h)) - vecMin (V' T) := by
      unfold gapAt
      rw [vecMax_sub_const, hminT]
      ring
    rw [hgapS]
    have hgap' : gapAt S' T = vecMax (U' T) - vecMin (V' T) := rfl
    rw [hgap']
    linarith
  refine ⟨S', ?_, hgap⟩
  intro τ hτ
  exact ⟨hrow' τ hτ, hcol' τ hτ⟩

end ColDeletion



lemma combine_finite_bounds {ι : Type*} (s : Finset ι) (P : ι → ℝ → ℕ → Prop)
    (h : ∀ i ∈ s, ∃ δ0 > 0, ∃ N0, ∀ δ > 0, δ ≤ δ0 → ∀ N ≥ N0, P i δ N) :
    ∃ δ0 > 0, ∃ N0, ∀ δ > 0, δ ≤ δ0 → ∀ N ≥ N0, ∀ i ∈ s, P i δ N := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, by norm_num, 0, by
        intro δ hδ hδle N hN i hi
        simp at hi⟩
  | insert a s ha ih =>
      obtain ⟨δa, hδa, Na, hNa⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨δs, hδs, Ns, hNs⟩ :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      refine ⟨min δa δs, lt_min hδa hδs, max Na Ns, ?_⟩
      intro δ hδ hδle N hN i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hNa δ hδ (le_trans hδle (min_le_left _ _)) N
          (le_trans (le_max_left _ _) hN)
      · exact hNs δ hδ (le_trans hδle (min_le_right _ _)) N
          (le_trans (le_max_right _ _) hN) i his



section BaseAndAux
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

lemma vecMax_eq_of_subsingleton [Subsingleton A] (v : A → ℝ) :
    vecMax v = v (Classical.arbitrary A) := by
  apply le_antisymm
  · apply vecMax_le
    intro a
    have : a = Classical.arbitrary A := Subsingleton.elim _ _
    rw [this]
  · exact le_vecMax v _

lemma vecMin_eq_of_subsingleton [Subsingleton B] (v : B → ℝ) :
    vecMin v = v (Classical.arbitrary B) := by
  apply le_antisymm
  · have := vecMin_le v (Classical.arbitrary B); exact this
  · apply le_vecMin
    intro b
    have : b = Classical.arbitrary B := Subsingleton.elim _ _
    rw [this]

lemma gapAt_eq_zero_of_singletons {u : A → B → ℝ} (S : ApproxSystem u)
    (hA : Fintype.card A = 1) (hB : Fintype.card B = 1) (N : ℕ) :
    gapAt S N = 0 := by
  classical
  haveI hAsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  haveI hBsub : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let a0 : A := Classical.arbitrary A
  let b0 : B := Classical.arbitrary B
  have hα : ∀ t, S.α t a0 = 1 := by
    intro t
    have hsum := (S.α t).sum_one
    rw [Finset.sum_eq_single a0] at hsum
    · exact hsum
    · intro x _ hx
      exact absurd (Subsingleton.elim x a0) hx
    · intro h; exact absurd (Finset.mem_univ a0) h
  have hβ : ∀ t, S.β t b0 = 1 := by
    intro t
    have hsum := (S.β t).sum_one
    rw [Finset.sum_eq_single b0] at hsum
    · exact hsum
    · intro x _ hx
      exact absurd (Subsingleton.elim x b0) hx
    · intro h; exact absurd (Finset.mem_univ b0) h
  have hpayU : ∀ t, payoff u (Mix.pure a0) (S.β t) = u a0 b0 := by
    intro t
    rw [payoff_pure_left]
    rw [Finset.sum_eq_single b0]
    · rw [hβ t]; ring
    · intro x _ hx; exact absurd (Subsingleton.elim x b0) hx
    · intro h; exact absurd (Finset.mem_univ b0) h
  have hpayV : ∀ t, payoff u (S.α t) (Mix.pure b0) = u a0 b0 := by
    intro t
    rw [payoff_pure_right]
    rw [Finset.sum_eq_single a0]
    · rw [hα t]; ring
    · intro x _ hx; exact absurd (Subsingleton.elim x a0) hx
    · intro h; exact absurd (Finset.mem_univ a0) h
  have hU0 : S.U 0 a0 = 0 := by
    have hmax := S.U0_max
    rw [vecMax_eq_of_subsingleton (S.U 0)] at hmax
    exact hmax
  have hV0 : S.V 0 b0 = 0 := by
    have hmin := S.V0_min
    rw [vecMin_eq_of_subsingleton (S.V 0)] at hmin
    exact hmin
  have hUV : ∀ t, S.U t a0 = S.V t b0 := by
    intro t
    induction t with
    | zero => rw [hU0, hV0]
    | succ t ih =>
        have h1 := S.U_step t a0
        have h2 := S.V_step t b0
        rw [hpayU t] at h1
        rw [hpayV t] at h2
        rw [h1, h2, ih]
  unfold gapAt
  rw [vecMax_eq_of_subsingleton (S.U N), vecMin_eq_of_subsingleton (S.V N), hUV N]
  ring

end BaseAndAux



lemma half_mul_lt_floor {a : ℝ} (ha : 2 ≤ a) : a / 2 < (Nat.floor a : ℝ) := by
  let T := Nat.floor a
  have hlt : a < (T : ℝ) + 1 := Nat.lt_floor_add_one a
  have hT1 : 1 ≤ T := by
    by_contra h
    have hT0 : T = 0 := by omega
    have ha1 : a < 1 := by
      have := Nat.floor_eq_zero.mp hT0
      simpa using this
    linarith
  have hle : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by
    exact_mod_cast (show T + 1 ≤ 2 * T by omega)
  linarith

set_option maxHeartbeats 2000000 in
theorem finite_horizon_bound (d : ℕ) :
    ∀ {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
      (u : A → B → ℝ), Fintype.card A + Fintype.card B = d →
      ∀ ε : ℝ, 0 < ε → ∃ δ0 > 0, ∃ N0,
        ∀ δ > 0, δ ≤ δ0 → ∀ N ≥ N0,
          ∀ S : ApproxSystem u, ErrBound S N δ → gapAt S N ≤ ε * N := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A B instFA instFB nonA nonB u hcard ε hε
    classical
    have hcardApos : 0 < Fintype.card A :=
      Fintype.card_pos_iff.mpr (inferInstance : Nonempty A)
    have hcardBpos : 0 < Fintype.card B :=
      Fintype.card_pos_iff.mpr (inferInstance : Nonempty B)
    by_cases hd : d ≤ 2
    · have hge2 : 2 ≤ d := by omega
      have hd2 : d = 2 := le_antisymm hd hge2
      have hca : Fintype.card A = 1 := by omega
      have hcb : Fintype.card B = 1 := by omega
      refine ⟨1, by norm_num, 0, ?_⟩
      intro δ hδ hδle N hN S hS
      rw [gapAt_eq_zero_of_singletons S hca hcb N]
      exact mul_nonneg (le_of_lt hε) (Nat.cast_nonneg N)
    · have hd3 : 3 ≤ d := by omega
      have hlt : d - 1 < d := by omega
      have rowExists : ∃ δR > 0, ∃ NR,
          ∀ (hA2 : 1 < Fintype.card A) (i : A)
            (hne : Nonempty {a // a ≠ i})
            (S' : @ApproxSystem _ _ _ _ hne _ (fun (a : {a // a ≠ i}) (b : B) => u a.val b)),
            ∀ δ' > 0, δ' ≤ δR → ∀ N' ≥ NR,
              ErrBound S' N' δ' → gapAt S' N' ≤ (ε / 4) * N' := by
        by_cases hA2 : 1 < Fintype.card A
        · letI hneAll : ∀ i : A, Nonempty {a // a ≠ i} := fun i => by
            obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card hA2 i
            exact ⟨⟨b, hb⟩⟩
          have hsub : ∀ i ∈ (Finset.univ : Finset A),
              ∃ δ0 > 0, ∃ N0, ∀ δ' > 0, δ' ≤ δ0 → ∀ N' ≥ N0,
                ∀ S' : ApproxSystem (fun (a : {a // a ≠ i}) (b : B) => u a.val b),
                  ErrBound S' N' δ' → gapAt S' N' ≤ (ε / 4) * N' := by
            intro i _
            have hcsub : Fintype.card {a // a ≠ i} + Fintype.card B = d - 1 := by
              have hc : Fintype.card {a // a ≠ i} = Fintype.card A - 1 := by
                have h := Fintype.card_subtype_compl (fun a : A => a = i)
                have h1 : Fintype.card {a : A // a = i} = 1 := Fintype.card_subtype_eq i
                have h2 : Fintype.card {a : A // ¬ (a = i)} = Fintype.card A - 1 := by
                  simpa [h1] using h
                simpa [ne_eq] using h2
              omega
            exact ih (d - 1) hlt (fun (a : {a // a ≠ i}) (b : B) => u a.val b)
              hcsub (ε / 4) (by linarith)
          obtain ⟨δR, hδR, NR, hNR⟩ :=
            combine_finite_bounds (Finset.univ : Finset A)
              (fun i δ' N' => ∀ S' : ApproxSystem (fun (a : {a // a ≠ i}) (b : B) => u a.val b),
                ErrBound S' N' δ' → gapAt S' N' ≤ (ε / 4) * N') hsub
          refine ⟨δR, hδR, NR, ?_⟩
          intro hA2' i hne S' δ' hδ' hδle N' hN' hErr
          exact hNR δ' hδ' hδle N' hN' i (Finset.mem_univ i) S' hErr
        · refine ⟨1, by norm_num, 0, ?_⟩
          intro hA2' i hne S' δ' hδ' hδle N' hN' hErr
          exact absurd hA2' hA2
      have colExists : ∃ δC > 0, ∃ NC,
          ∀ (hB2 : 1 < Fintype.card B) (j : B)
            (hne : Nonempty {b // b ≠ j})
            (S' : @ApproxSystem _ _ _ _ _ hne (fun (a : A) (b : {b // b ≠ j}) => u a b.val)),
            ∀ δ' > 0, δ' ≤ δC → ∀ N' ≥ NC,
              ErrBound S' N' δ' → gapAt S' N' ≤ (ε / 4) * N' := by
        by_cases hB2 : 1 < Fintype.card B
        · letI hneAll : ∀ j : B, Nonempty {b // b ≠ j} := fun j => by
            obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card hB2 j
            exact ⟨⟨b, hb⟩⟩
          have hsub : ∀ j ∈ (Finset.univ : Finset B),
              ∃ δ0 > 0, ∃ N0, ∀ δ' > 0, δ' ≤ δ0 → ∀ N' ≥ N0,
                ∀ S' : ApproxSystem (fun (a : A) (b : {b // b ≠ j}) => u a b.val),
                  ErrBound S' N' δ' → gapAt S' N' ≤ (ε / 4) * N' := by
            intro j _
            have hcsub : Fintype.card A + Fintype.card {b // b ≠ j} = d - 1 := by
              have hc : Fintype.card {b // b ≠ j} = Fintype.card B - 1 := by
                have h := Fintype.card_subtype_compl (fun b : B => b = j)
                have h1 : Fintype.card {b : B // b = j} = 1 := Fintype.card_subtype_eq j
                have h2 : Fintype.card {b : B // ¬ (b = j)} = Fintype.card B - 1 := by
                  simpa [h1] using h
                simpa [ne_eq] using h2
              omega
            exact ih (d - 1) hlt (fun (a : A) (b : {b // b ≠ j}) => u a b.val)
              hcsub (ε / 4) (by linarith)
          obtain ⟨δC, hδC, NC, hNC⟩ :=
            combine_finite_bounds (Finset.univ : Finset B)
              (fun j δ' N' => ∀ S' : ApproxSystem (fun (a : A) (b : {b // b ≠ j}) => u a b.val),
                ErrBound S' N' δ' → gapAt S' N' ≤ (ε / 4) * N') hsub
          refine ⟨δC, hδC, NC, ?_⟩
          intro hB2' j hne S' δ' hδ' hδle N' hN' hErr
          exact hNC δ' hδ' hδle N' hN' j (Finset.mem_univ j) S' hErr
        · refine ⟨1, by norm_num, 0, ?_⟩
          intro hB2' j hne S' δ' hδ' hδle N' hN' hErr
          exact absurd hB2' hB2
      obtain ⟨δR, hδR, NR, hRowB⟩ := rowExists
      obtain ⟨δC, hδC, NC, hColB⟩ := colExists
      let δ_sub := min δR δC
      let N_sub := max NR NC
      have hδ_sub : 0 < δ_sub := lt_min hδR hδC
      let M := entryBound u
      have hM : 0 ≤ M := entryBound_nonneg u
      let scale := M + 1
      have hscale : 0 < scale := by dsimp [scale]; linarith
      let η := min (1 / 4) (ε / (64 * scale))
      have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
      have hη_le : η ≤ 1 / 4 := min_le_left _ _
      have hη_le_eps : η ≤ ε / (64 * scale) := min_le_right _ _
      let β := min (1 / 4) (ε / 64)
      have hβ0 : 0 < β := lt_min (by norm_num) (by positivity)
      have hβ_le : β ≤ 1 / 4 := min_le_left _ _
      have hβ_le_eps : β ≤ ε / 64 := min_le_right _ _
      have hCaseA : 4 * M * η + 2 * β ≤ ε / 4 := by
        have h1 : 4 * M * η ≤ 4 * scale * η := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hη0)
          linarith
        have h2 : 4 * scale * η ≤ 4 * scale * (ε / (64 * scale)) := by
          apply mul_le_mul_of_nonneg_left hη_le_eps
          linarith
        have h3 : 4 * scale * (ε / (64 * scale)) = ε / 16 := by
          field_simp [show scale ≠ 0 by linarith]; ring
        have h4 : 2 * β ≤ 2 * (ε / 64) := by linarith
        have h5 : 2 * (ε / 64) = ε / 32 := by ring
        linarith
      let δ0 := min (β / 2)
        (min (δ_sub * β / (8 * scale))
          (min (ε * η * δ_sub / (64 * scale))
            (min (ε * β / (32 * scale)) (1 / 2))))
      have hδ0 : 0 < δ0 := by
        dsimp [δ0]
        repeat' apply lt_min
        · positivity
        · positivity
        · positivity
        · positivity
        · norm_num
      let Lf : ℕ := max (Nat.ceil (((N_sub : ℝ) + 2) / η)) (Nat.ceil (2 / η))
      let N0 : ℕ := max 1 (max Lf (max (Nat.ceil (8 * M * (Lf : ℝ) / ε))
        (Nat.ceil (16 * M / ε))))
      refine ⟨δ0, hδ0, N0, ?_⟩
      intro δ hδ hδle N hN S hS
      have hle1 : δ ≤ β / 2 := le_trans hδle (min_le_left _ _)
      have hle2 : δ ≤ min (δ_sub * β / (8 * scale))
          (min (ε * η * δ_sub / (64 * scale))
            (min (ε * β / (32 * scale)) (1 / 2))) :=
        le_trans hδle (min_le_right _ _)
      have hle2a : δ ≤ δ_sub * β / (8 * scale) := le_trans hle2 (min_le_left _ _)
      have hle3b : δ ≤ min (ε * η * δ_sub / (64 * scale))
          (min (ε * β / (32 * scale)) (1 / 2)) := le_trans hle2 (min_le_right _ _)
      have hle3 : δ ≤ ε * η * δ_sub / (64 * scale) := le_trans hle3b (min_le_left _ _)
      have hle4b : δ ≤ min (ε * β / (32 * scale)) (1 / 2) := le_trans hle3b (min_le_right _ _)
      have hle4 : δ ≤ ε * β / (32 * scale) := le_trans hle4b (min_le_left _ _)
      have hle5 : δ ≤ 1 / 2 := le_trans hle4b (min_le_right _ _)
      have hNge1 : 1 ≤ N := le_trans (le_max_left _ _) hN
      have hN0r : max Lf (max (Nat.ceil (8 * M * (Lf : ℝ) / ε))
          (Nat.ceil (16 * M / ε))) ≤ N := le_trans (le_max_right _ _) hN
      have hNgeLf : Lf ≤ N := le_trans (le_max_left _ _) hN0r
      have hNceil8 : Nat.ceil (8 * M * (Lf : ℝ) / ε) ≤ N := by
        have h1 : Nat.ceil (8 * M * (Lf : ℝ) / ε) ≤
            max (Nat.ceil (8 * M * (Lf : ℝ) / ε)) (Nat.ceil (16 * M / ε)) := le_max_left _ _
        exact le_trans h1 (le_trans (le_max_right _ _) hN0r)
      have hNceil16 : Nat.ceil (16 * M / ε) ≤ N := by
        have h1 : Nat.ceil (16 * M / ε) ≤
            max (Nat.ceil (8 * M * (Lf : ℝ) / ε)) (Nat.ceil (16 * M / ε)) := le_max_right _ _
        exact le_trans h1 (le_trans (le_max_right _ _) hN0r)
      have hNpos : 0 < N := by omega
      have hTailLf : 2 * M * (Lf : ℝ) ≤ ε * (N : ℝ) / 4 := by
        have hx : 8 * M * (Lf : ℝ) / ε ≤ (Nat.ceil (8 * M * (Lf : ℝ) / ε) : ℝ) :=
          Nat.le_ceil _
        have hx2 : (Nat.ceil (8 * M * (Lf : ℝ) / ε) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast hNceil8
        have hle : 8 * M * (Lf : ℝ) / ε ≤ (N : ℝ) := le_trans hx hx2
        have h2 : 8 * M * (Lf : ℝ) ≤ ε * (N : ℝ) := by
          have := (div_le_iff₀ hε).mp hle
          linarith
        linarith
      have hTailM : 2 * M ≤ ε * (N : ℝ) / 8 := by
        have hx : 16 * M / ε ≤ (Nat.ceil (16 * M / ε) : ℝ) := Nat.le_ceil _
        have hx2 : (Nat.ceil (16 * M / ε) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNceil16
        have hle : 16 * M / ε ≤ (N : ℝ) := le_trans hx hx2
        have h2 : 16 * M ≤ ε * (N : ℝ) := by
          have := (div_le_iff₀ hε).mp hle
          linarith
        linarith
      have hδh_half : δ / β ≤ 1 / 2 := by
        rw [div_le_iff₀ hβ0]; linarith [hle1]
      have hδh0 : 0 ≤ δ / β := le_of_lt (div_pos hδ hβ0)
      have hE_nonneg : 0 ≤ δ * (N : ℝ) :=
        mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg N)
      have hδ_ratio1 : 4 * M * (δ / β) ≤ δ_sub / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hle2a (by positivity : 0 ≤ 4 * M / β)
        have hleft : (4 * M / β) * δ = 4 * M * (δ / β) := by ring
        have hright : (4 * M / β) * (δ_sub * β / (8 * scale)) =
            M * δ_sub / (2 * scale) := by
          field_simp [hβ0.ne', hscale.ne']; ring
        rw [hleft, hright] at hmul
        have hMle : M ≤ scale := by dsimp [scale]; linarith
        have hfin : M * δ_sub / (2 * scale) ≤ δ_sub / 2 := by
          rw [div_le_div_iff₀ (by positivity : 0 < 2 * scale) (by norm_num : (0 : ℝ) < 2)]
          nlinarith [hδ_sub, hMle, hscale]
        linarith
      have hδ_tail : 8 * M * δ / (η * δ_sub) ≤ ε / 8 := by
        have hmul := mul_le_mul_of_nonneg_left hle3
          (by positivity : 0 ≤ 8 * M / (η * δ_sub))
        have hleft : (8 * M / (η * δ_sub)) * δ = 8 * M * δ / (η * δ_sub) := by ring
        have hright : (8 * M / (η * δ_sub)) * (ε * η * δ_sub / (64 * scale)) =
            ε * M / (8 * scale) := by
          field_simp [hη0.ne', hδ_sub.ne', hscale.ne']; ring
        rw [hleft, hright] at hmul
        have hMle : M ≤ scale := by dsimp [scale]; linarith
        have hfin : ε * M / (8 * scale) ≤ ε / 8 := by
          rw [div_le_div_iff₀ (by positivity : 0 < 8 * scale) (by norm_num : (0 : ℝ) < 8)]
          nlinarith [hε, hMle, hscale]
        linarith
      have hδ_Nterm : 2 * M * (δ / β) ≤ ε / 16 := by
        have hmul := mul_le_mul_of_nonneg_left hle4 (by positivity : 0 ≤ 2 * M / β)
        have hleft : (2 * M / β) * δ = 2 * M * (δ / β) := by ring
        have hright : (2 * M / β) * (ε * β / (32 * scale)) =
            ε * M / (16 * scale) := by
          field_simp [hβ0.ne', hscale.ne']; ring
        rw [hleft, hright] at hmul
        have hMle : M ≤ scale := by dsimp [scale]; linarith
        have hfin : ε * M / (16 * scale) ≤ ε / 16 := by
          rw [div_le_div_iff₀ (by positivity : 0 < 16 * scale) (by norm_num : (0 : ℝ) < 16)]
          nlinarith [hε, hMle, hscale]
        linarith
      let L : ℕ := max Lf (Nat.ceil (4 * δ * (N : ℝ) / (η * δ_sub)))
      let Cstop : ℝ := max (2 * M * (L : ℝ)) ((4 * M * η + 2 * β) * (N : ℝ))
      let F : ℕ → ℝ := fun n => Cstop + (ε / 4) * (n : ℝ) + 2 * M * (n : ℝ) * (δ / β)
      have h2ML : 2 * M * (L : ℝ) ≤ ε * (N : ℝ) / 4 := by
        let x : ℝ := 4 * δ * (N : ℝ) / (η * δ_sub)
        have hx0 : 0 ≤ x := by dsimp [x]; positivity
        have hceil_le : 2 * M * (Nat.ceil x : ℝ) ≤ ε * (N : ℝ) / 4 := by
          have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
          have hMexpr : 2 * M * (x + 1) =
              8 * M * δ * (N : ℝ) / (η * δ_sub) + 2 * M := by
            dsimp [x]; field_simp [hη0.ne', hδ_sub.ne']; ring
          have hδN : 8 * M * δ * (N : ℝ) / (η * δ_sub) ≤ ε * (N : ℝ) / 8 := by
            have hmul := mul_le_mul_of_nonneg_left hδ_tail (Nat.cast_nonneg N)
            have hleft : (N : ℝ) * (8 * M * δ / (η * δ_sub)) =
                8 * M * δ * (N : ℝ) / (η * δ_sub) := by ring
            have hright : (N : ℝ) * (ε / 8) = ε * (N : ℝ) / 8 := by ring
            rw [hleft, hright] at hmul
            exact hmul
          have hsum : 2 * M * (x + 1) ≤ ε * (N : ℝ) / 8 + 2 * M := by
            rw [hMexpr]; linarith
          have h2 : 2 * M * (x + 1) ≤ ε * (N : ℝ) / 4 := by
            linarith [hTailM]
          nlinarith
        have hLdef : L = max Lf (Nat.ceil x) := rfl
        by_cases hmax : Lf ≤ Nat.ceil x
        · have hLeq : (L : ℝ) = (Nat.ceil x : ℝ) := by
            rw [hLdef, max_eq_right hmax]
          rw [hLeq]; exact hceil_le
        · have hge : Nat.ceil x ≤ Lf := le_of_not_ge hmax
          have hLeq : (L : ℝ) = (Lf : ℝ) := by
            rw [hLdef, max_eq_left hge]
          rw [hLeq]; exact hTailLf
      have hC1 : (4 * M * η + 2 * β) * (N : ℝ) ≤ ε * (N : ℝ) / 4 := by
        have hm := mul_le_mul_of_nonneg_right hCaseA (by positivity : 0 ≤ (N : ℝ))
        nlinarith
      have hCstop_le : Cstop ≤ ε * (N : ℝ) / 4 := by
        dsimp [Cstop]
        exact max_le h2ML hC1
      have hMain : ∀ n, n ≤ N → gapAt S n ≤ F n := by
        intro n
        refine Nat.strong_induction_on n ?_
        intro n ih hnN
        by_cases hnL : n < L
        · have htriv := gap_trivial_bound S n
          have hnLle : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hnL
          have hML : 2 * M * (L : ℝ) ≤ Cstop := le_max_left _ _
          have hMnL : 2 * M * (n : ℝ) ≤ Cstop := by
            have h1 : 2 * M * (n : ℝ) ≤ 2 * M * (L : ℝ) :=
              mul_le_mul_of_nonneg_left hnLle (by linarith)
            linarith
          have hFn_ge : Cstop ≤ F n := by
            dsimp [F]
            have h1 : 0 ≤ (ε / 4) * (n : ℝ) :=
              mul_nonneg (by linarith) (Nat.cast_nonneg n)
            have h2 : 0 ≤ 2 * M * (n : ℝ) * (δ / β) :=
              mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n)) hδh0
            linarith
          have hcomm : 2 * (n : ℝ) * M = 2 * M * (n : ℝ) := by ring
          linarith
        · have hLn : L ≤ n := le_of_not_gt hnL
          let T : ℕ := Nat.floor (η * (n : ℝ))
          have hLf_le_n : Lf ≤ n := le_trans (le_max_left _ _) hLn
          have hceil8n : Nat.ceil (((N_sub : ℝ) + 2) / η) ≤ n := by
            have h1 : Nat.ceil (((N_sub : ℝ) + 2) / η) ≤ Lf :=
              le_max_left _ _
            exact le_trans h1 hLf_le_n
          have hceil2n : Nat.ceil (2 / η) ≤ n := by
            have h1 : Nat.ceil (2 / η) ≤ Lf := le_max_right _ _
            exact le_trans h1 hLf_le_n
          have hx1_le_n : ((N_sub : ℝ) + 2) / η ≤ (n : ℝ) := by
            have h1 : ((N_sub : ℝ) + 2) / η ≤
                (Nat.ceil (((N_sub : ℝ) + 2) / η) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil (((N_sub : ℝ) + 2) / η) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast hceil8n
            linarith
          have hx2_le_n : 2 / η ≤ (n : ℝ) := by
            have h1 : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil (2 / η) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hceil2n
            linarith
          have hηn_ge : (N_sub : ℝ) + 2 ≤ η * (n : ℝ) := by
            have h := (div_le_iff₀ hη0).mp hx1_le_n
            linarith
          have hηn_ge2 : 2 ≤ η * (n : ℝ) := by
            have h := (div_le_iff₀ hη0).mp hx2_le_n
            linarith
          have hTlow : η * (n : ℝ) / 2 < (T : ℝ) := half_mul_lt_floor hηn_ge2
          have hTle_eta : (T : ℝ) ≤ η * (n : ℝ) :=
            Nat.floor_le (by positivity : 0 ≤ η * (n : ℝ))
          have hT_ge_Nsub : N_sub ≤ T := by
            have hltT : η * (n : ℝ) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
            have hreal : (N_sub : ℝ) ≤ (T : ℝ) := by linarith
            exact_mod_cast hreal
          have hTpos : 0 < T := by
            have hreal : (0 : ℝ) < (T : ℝ) := by linarith
            exact_mod_cast hreal
          have hLf_pos : 0 < Lf := by
            have hceilpos : 0 < Nat.ceil (2 / η) := Nat.ceil_pos.mpr (by positivity)
            exact lt_of_lt_of_le hceilpos (le_max_right _ _)
          have hnpos : 0 < n := lt_of_lt_of_le hLf_pos hLf_le_n
          have hTle_n : (T : ℝ) ≤ (n : ℝ) := by
            have hηn_le : η * (n : ℝ) ≤ (n : ℝ) := by
              have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              nlinarith [hη_le, hn0]
            linarith
          have hTlt_n : T < n := by
            have hreal_le : (T : ℝ) ≤ (n : ℝ) := hTle_n
            have hreal_lt : (T : ℝ) < (n : ℝ) := by
              have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
              nlinarith [hTle_eta, hη_le]
            exact_mod_cast hreal_lt
          let h := n - T
          have hhT : h + T = n := Nat.sub_add_cancel (le_of_lt hTlt_n)
          have hh_lt : h < n := by omega
          have hNh : h ≤ N := le_trans (le_of_lt hh_lt) hnN
          have hxbig_le_n : 4 * δ * (N : ℝ) / (η * δ_sub) ≤ (n : ℝ) := by
            have hceil : Nat.ceil (4 * δ * (N : ℝ) / (η * δ_sub)) ≤ L := by
              rw [show L = max Lf (Nat.ceil (4 * δ * (N : ℝ) / (η * δ_sub))) from rfl]
              exact le_max_right _ _
            have h1 : 4 * δ * (N : ℝ) / (η * δ_sub) ≤
                (Nat.ceil (4 * δ * (N : ℝ) / (η * δ_sub)) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil (4 * δ * (N : ℝ) / (η * δ_sub)) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (le_trans hceil hLn)
            linarith
          have h2E_le_T : 2 * (δ * (N : ℝ)) ≤ δ_sub * (T : ℝ) := by
            have h4 : 4 * δ * (N : ℝ) ≤ η * δ_sub * (n : ℝ) := by
              have := (div_le_iff₀ (by positivity : 0 < η * δ_sub)).mp hxbig_le_n
              nlinarith
            have h5 : 2 * δ * (N : ℝ) ≤ δ_sub * (η * (n : ℝ) / 2) := by
              nlinarith [h4]
            have h6 : δ_sub * (η * (n : ℝ) / 2) < δ_sub * (T : ℝ) :=
              mul_lt_mul_of_pos_left hTlow hδ_sub
            linarith
          have hT_Nsub : N_sub ≤ T := hT_ge_Nsub
          by_cases hElig : RowsEligible S h n (β * (N : ℝ)) ∧
              ColsEligible S h n (β * (N : ℝ))
          ·
            have hgapA := gap_le_of_eligible S (le_of_lt hh_lt) hElig.1 hElig.2
            have hnh : n - h = T := by omega
            rw [hnh] at hgapA
            have hTle_etaN : (T : ℝ) ≤ η * (N : ℝ) := by
              have h1 : (T : ℝ) ≤ η * (n : ℝ) := hTle_eta
              have h2 : η * (n : ℝ) ≤ η * (N : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hnN) (le_of_lt hη0)
              linarith
            have hstepA : 4 * (T : ℝ) * M + 2 * (β * (N : ℝ)) ≤
                (4 * M * η + 2 * β) * (N : ℝ) := by
              have h1 : 4 * (T : ℝ) * M ≤ 4 * (η * (N : ℝ)) * M :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTle_etaN (by norm_num))
                  hM
              have h2 : 4 * (η * (N : ℝ)) * M = 4 * M * η * (N : ℝ) := by ring
              have h3 : 2 * (β * (N : ℝ)) = 2 * β * (N : ℝ) := by ring
              nlinarith
            have hC1le : (4 * M * η + 2 * β) * (N : ℝ) ≤ Cstop := le_max_right _ _
            have hFge : Cstop ≤ F n := by
              dsimp [F]
              have h1 : 0 ≤ (ε / 4) * (n : ℝ) :=
                mul_nonneg (by linarith) (Nat.cast_nonneg n)
              have h2 : 0 ≤ 2 * M * (n : ℝ) * (δ / β) :=
                mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n)) hδh0
              linarith
            linarith
          ·
            have hnot : ¬RowsEligible S h n (β * (N : ℝ)) ∨
                ¬ColsEligible S h n (β * (N : ℝ)) := not_and_or.mp hElig
            rcases hnot with hnotR | hnotC
            ·
              have hex : ∃ a0 : A, ∀ t, h ≤ t → t ≤ n →
                  S.U t a0 < vecMax (S.U t) - β * (N : ℝ) := by
                by_contra hcon
                apply hnotR
                intro a
                by_contra hno
                apply hcon
                refine ⟨a, ?_⟩
                intro t ht1 ht2
                by_contra hge
                exact hno ⟨t, ht1, ht2, by linarith⟩
              obtain ⟨a0, ha0⟩ := hex
              have hinel : ∀ τ : ℕ, τ ≤ T →
                  S.U (h + τ) a0 < vecMax (S.U (h + τ)) - β * (N : ℝ) := by
                intro τ hτ
                have ht2 : h + τ ≤ n := by omega
                exact ha0 (h + τ) (Nat.le_add_right h τ) ht2
              have hne : Nonempty {a // a ≠ a0} := by
                obtain ⟨aStar, haStar⟩ := exists_vecMax (S.U h)
                have hne' : aStar ≠ a0 := by
                  intro heq
                  have h0 : S.U h a0 < vecMax (S.U h) - β * (N : ℝ) := by
                    simpa using hinel 0 (Nat.zero_le T)
                  have hβNpos : 0 < β * (N : ℝ) :=
                    mul_pos hβ0 (by exact_mod_cast hNpos)
                  rw [haStar] at h0
                  subst heq
                  linarith
                exact ⟨⟨aStar, hne'⟩⟩
              have hA2 : 1 < Fintype.card A := by
                have hcpos : 0 < Fintype.card {a // a ≠ a0} :=
                  Fintype.card_pos_iff.mpr hne
                have hc : Fintype.card {a // a ≠ a0} = Fintype.card A - 1 := by
                  have hcompl := Fintype.card_subtype_compl (fun a : A => a = a0)
                  have h1 : Fintype.card {a : A // a = a0} = 1 := Fintype.card_subtype_eq a0
                  have h2 : Fintype.card {a : A // ¬ (a = a0)} = Fintype.card A - 1 := by
                    simpa [h1] using hcompl
                  simpa [ne_eq] using h2
                omega
              letI : Nonempty {a // a ≠ a0} := hne
              have hρ : 0 < β * (N : ℝ) := mul_pos hβ0 (by exact_mod_cast hNpos)
              have hErow : ∀ τ, τ < T →
                  rowErr S (h + τ) ≤ δ * (N : ℝ) ∧ colErr S (h + τ) ≤ δ * (N : ℝ) := by
                intro τ hτ
                have htN : h + τ < N := by omega
                exact hS (h + τ) htN
              have hw : ∀ τ, τ < T → S.α (h + τ) a0 ≤ δ / β := by
                intro τ hτ
                have hrow := (hS (h + τ) (by omega : h + τ < N)).1
                have hle_w := row_weight_le S (h + τ) a0 hρ (hinel τ (le_of_lt hτ)) hrow
                have hdiv : (δ * (N : ℝ)) / (β * (N : ℝ)) = δ / β := by
                  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hNpos)
                  field_simp [hβ0.ne', hNne]
                rwa [hdiv] at hle_w
              have hw_half : δ / β ≤ 1 / 2 := hδh_half
              have hwmax0 : 0 ≤ δ / β := hδh0
              obtain ⟨S', hBounds, hgapDel⟩ :=
                row_deleted_system S a0 h T (ρ := β * (N : ℝ)) (wmax := δ / β)
                  (E := δ * (N : ℝ)) hρ hw_half hwmax0 hE_nonneg hinel hw hErow
              have hErrS' : ErrBound S' T δ_sub := by
                intro τ hτ
                obtain ⟨hr, hc⟩ := hBounds τ hτ
                constructor
                · have hconv : rowErr S' τ ≤ 2 * (δ * (N : ℝ)) := by
                    simpa [mul_assoc] using hr
                  exact le_trans hconv h2E_le_T
                · have h1 : δ * (N : ℝ) ≤ δ_sub * (T : ℝ) / 2 := by
                    linarith [h2E_le_T]
                  have h2 : 4 * M * ((T : ℝ) * (δ / β)) ≤ δ_sub * (T : ℝ) / 2 := by
                    have htmp : 4 * M * ((T : ℝ) * (δ / β)) =
                        (T : ℝ) * (4 * M * (δ / β)) := by ring
                    rw [htmp]
                    have hmul := mul_le_mul_of_nonneg_left hδ_ratio1 (Nat.cast_nonneg T)
                    have hrhs : (T : ℝ) * (δ_sub / 2) = δ_sub * (T : ℝ) / 2 := by ring
                    linarith
                  linarith
              have hgapSub := hRowB hA2 a0 hne S' δ_sub hδ_sub
                (min_le_left _ _) T (le_trans (le_max_left _ _) hT_Nsub) hErrS'
              have hgapDel' : gapAt S n - gapAt S h ≤
                  gapAt S' T + 2 * M * ((T : ℝ) * (δ / β)) := by
                simpa [hhT] using hgapDel
              have hgapn : gapAt S n ≤ gapAt S h + (ε / 4) * (T : ℝ) +
                  2 * M * ((T : ℝ) * (δ / β)) := by
                linarith [hgapDel', hgapSub]
              have hih : gapAt S h ≤ F h := ih h hh_lt hNh
              have hFdiff : F n = F h + (ε / 4) * (T : ℝ) +
                  2 * M * ((T : ℝ) * (δ / β)) := by
                dsimp [F]
                have hnR : (n : ℝ) = (h : ℝ) + (T : ℝ) := by exact_mod_cast hhT.symm
                rw [hnR]
                ring
              rw [hFdiff]
              linarith
            ·
              have hex : ∃ b0 : B, ∀ t, h ≤ t → t ≤ n →
                  vecMin (S.V t) + β * (N : ℝ) < S.V t b0 := by
                by_contra hcon
                apply hnotC
                intro b
                by_contra hno
                apply hcon
                refine ⟨b, ?_⟩
                intro t ht1 ht2
                by_contra hle
                exact hno ⟨t, ht1, ht2, by linarith⟩
              obtain ⟨b0, hb0⟩ := hex
              have hinel : ∀ τ : ℕ, τ ≤ T →
                  vecMin (S.V (h + τ)) + β * (N : ℝ) < S.V (h + τ) b0 := by
                intro τ hτ
                have ht2 : h + τ ≤ n := by omega
                exact hb0 (h + τ) (Nat.le_add_right h τ) ht2
              have hne : Nonempty {b // b ≠ b0} := by
                obtain ⟨bStar, hbStar⟩ := exists_vecMin (S.V h)
                have hne' : bStar ≠ b0 := by
                  intro heq
                  have h0 : vecMin (S.V h) + β * (N : ℝ) < S.V h b0 := by
                    simpa using hinel 0 (Nat.zero_le T)
                  have hβNpos : 0 < β * (N : ℝ) :=
                    mul_pos hβ0 (by exact_mod_cast hNpos)
                  rw [hbStar] at h0
                  subst heq
                  linarith
                exact ⟨⟨bStar, hne'⟩⟩
              have hB2 : 1 < Fintype.card B := by
                have hcpos : 0 < Fintype.card {b // b ≠ b0} :=
                  Fintype.card_pos_iff.mpr hne
                have hc : Fintype.card {b // b ≠ b0} = Fintype.card B - 1 := by
                  have hcompl := Fintype.card_subtype_compl (fun b : B => b = b0)
                  have h1 : Fintype.card {b : B // b = b0} = 1 := Fintype.card_subtype_eq b0
                  have h2 : Fintype.card {b : B // ¬ (b = b0)} = Fintype.card B - 1 := by
                    simpa [h1] using hcompl
                  simpa [ne_eq] using h2
                omega
              letI : Nonempty {b // b ≠ b0} := hne
              have hρ : 0 < β * (N : ℝ) := mul_pos hβ0 (by exact_mod_cast hNpos)
              have hErow : ∀ τ, τ < T →
                  rowErr S (h + τ) ≤ δ * (N : ℝ) ∧ colErr S (h + τ) ≤ δ * (N : ℝ) := by
                intro τ hτ
                have htN : h + τ < N := by omega
                exact hS (h + τ) htN
              have hw : ∀ τ, τ < T → S.β (h + τ) b0 ≤ δ / β := by
                intro τ hτ
                have hcol := (hS (h + τ) (by omega : h + τ < N)).2
                have hle_w := col_weight_le S (h + τ) b0 hρ (hinel τ (le_of_lt hτ)) hcol
                have hdiv : (δ * (N : ℝ)) / (β * (N : ℝ)) = δ / β := by
                  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hNpos)
                  field_simp [hβ0.ne', hNne]
                rwa [hdiv] at hle_w
              have hw_half : δ / β ≤ 1 / 2 := hδh_half
              have hwmax0 : 0 ≤ δ / β := hδh0
              obtain ⟨S', hBounds, hgapDel⟩ :=
                col_deleted_system S b0 h T (ρ := β * (N : ℝ)) (wmax := δ / β)
                  (E := δ * (N : ℝ)) hρ hw_half hwmax0 hE_nonneg hinel hw hErow
              have hErrS' : ErrBound S' T δ_sub := by
                intro τ hτ
                obtain ⟨hr, hc⟩ := hBounds τ hτ
                constructor
                · have h1 : δ * (N : ℝ) ≤ δ_sub * (T : ℝ) / 2 := by
                    linarith [h2E_le_T]
                  have h2 : 4 * M * ((T : ℝ) * (δ / β)) ≤ δ_sub * (T : ℝ) / 2 := by
                    have htmp : 4 * M * ((T : ℝ) * (δ / β)) =
                        (T : ℝ) * (4 * M * (δ / β)) := by ring
                    rw [htmp]
                    have hmul := mul_le_mul_of_nonneg_left hδ_ratio1 (Nat.cast_nonneg T)
                    have hrhs : (T : ℝ) * (δ_sub / 2) = δ_sub * (T : ℝ) / 2 := by ring
                    linarith
                  linarith
                · have hconv : colErr S' τ ≤ 2 * (δ * (N : ℝ)) := by
                    simpa [mul_assoc] using hc
                  exact le_trans hconv h2E_le_T
              have hgapSub := hColB hB2 b0 hne S' δ_sub hδ_sub
                (min_le_right _ _) T (le_trans (le_max_right _ _) hT_Nsub) hErrS'
              have hgapDel' : gapAt S n - gapAt S h ≤
                  gapAt S' T + 2 * M * ((T : ℝ) * (δ / β)) := by
                simpa [hhT] using hgapDel
              have hgapn : gapAt S n ≤ gapAt S h + (ε / 4) * (T : ℝ) +
                  2 * M * ((T : ℝ) * (δ / β)) := by
                linarith [hgapDel', hgapSub]
              have hih : gapAt S h ≤ F h := ih h hh_lt hNh
              have hFdiff : F n = F h + (ε / 4) * (T : ℝ) +
                  2 * M * ((T : ℝ) * (δ / β)) := by
                dsimp [F]
                have hnR : (n : ℝ) = (h : ℝ) + (T : ℝ) := by exact_mod_cast hhT.symm
                rw [hnR]
                ring
              rw [hFdiff]
              linarith
      have hMainN : gapAt S N ≤ F N := hMain N (le_refl N)
      have hF_N : F N ≤ ε * (N : ℝ) := by
        dsimp [F]
        have h1 : 2 * M * (N : ℝ) * (δ / β) ≤ ε * (N : ℝ) / 16 := by
          have hm := mul_le_mul_of_nonneg_left hδ_Nterm (Nat.cast_nonneg N)
          have hleft : (N : ℝ) * (2 * M * (δ / β)) = 2 * M * (N : ℝ) * (δ / β) := by ring
          have hright : (N : ℝ) * (ε / 16) = ε * (N : ℝ) / 16 := by ring
          rw [hleft, hright] at hm
          exact hm
        have h2 : (ε / 4) * (N : ℝ) = ε * (N : ℝ) / 4 := by ring
        have h3 : Cstop + ε * (N : ℝ) / 4 + 2 * M * (N : ℝ) * (δ / β) ≤ ε * (N : ℝ) := by
          linarith [hCstop_le, h1]
        nlinarith
      exact le_trans hMainN hF_N


end ProofInfra




section RunBridge
variable {A B : Type*} [Fintype A] [Fintype B]
variable {u : A → B → ℝ}

noncomputable def runApproxSystem [Nonempty A] [Nonempty B]
    (r : SelfPlayRun u) : ApproxSystem u where
  U := fun t a => rowCum u r t a - vecMax (fun a' => rowCum u r 0 a')
  V := fun t b => colCum u r t b - vecMin (fun b' => colCum u r 0 b')
  α := fun t => r.p (t + 1)
  β := fun t => r.q (t + 1)
  U0_nonpos := by
    intro a
    exact sub_nonpos.mpr (le_vecMax (fun a' => rowCum u r 0 a') a)
  V0_nonneg := by
    intro b
    exact sub_nonneg.mpr (vecMin_le (fun b' => colCum u r 0 b') b)
  U0_max := by
    rw [vecMax_sub_const]
    ring
  V0_min := by
    rw [vecMin_sub_const]
    ring
  U_step := by
    intro t a
    rw [rowCum_succ]
    ring
  V_step := by
    intro t b
    rw [colCum_succ]
    ring

lemma runApproxSystem_rowErr [Nonempty A] [Nonempty B]
    (r : SelfPlayRun u) (t : ℕ) :
    rowErr (runApproxSystem (u := u) r) t =
      vecMax (fun a => rowCum u r t a) -
        ∑ a, r.p (t + 1) a * rowCum u r t a := by
  classical
  unfold rowErr
  dsimp [runApproxSystem]
  have hmax : vecMax (fun a => rowCum u r t a - vecMax (fun a' => rowCum u r 0 a')) =
      vecMax (fun a => rowCum u r t a) - vecMax (fun a' => rowCum u r 0 a') :=
    vecMax_sub_const _ _
  rw [hmax]
  have hsum : ∑ a, (r.p (t + 1)) a *
        (rowCum u r t a - vecMax (fun a' => rowCum u r 0 a')) =
      (∑ a, (r.p (t + 1)) a * rowCum u r t a) -
        vecMax (fun a' => rowCum u r 0 a') := by
    have hsplit : ∀ a, (r.p (t + 1)) a *
        (rowCum u r t a - vecMax (fun a' => rowCum u r 0 a')) =
        (r.p (t + 1)) a * rowCum u r t a -
          (r.p (t + 1)) a * vecMax (fun a' => rowCum u r 0 a') := by
      intro a; ring
    rw [Finset.sum_congr rfl (fun a _ => hsplit a), Finset.sum_sub_distrib, ← Finset.sum_mul,
      (r.p (t + 1)).sum_one, one_mul]
  rw [hsum]
  ring

lemma runApproxSystem_colErr [Nonempty A] [Nonempty B]
    (r : SelfPlayRun u) (t : ℕ) :
    colErr (runApproxSystem (u := u) r) t =
      (∑ b, r.q (t + 1) b * colCum u r t b) -
        vecMin (fun b => colCum u r t b) := by
  classical
  unfold colErr
  dsimp [runApproxSystem]
  have hmin : vecMin (fun b => colCum u r t b - vecMin (fun b' => colCum u r 0 b')) =
      vecMin (fun b => colCum u r t b) - vecMin (fun b' => colCum u r 0 b') :=
    vecMin_sub_const _ _
  rw [hmin]
  have hsum : ∑ b, (r.q (t + 1)) b *
        (colCum u r t b - vecMin (fun b' => colCum u r 0 b')) =
      (∑ b, (r.q (t + 1)) b * colCum u r t b) -
        vecMin (fun b' => colCum u r 0 b') := by
    have hsplit : ∀ b, (r.q (t + 1)) b *
        (colCum u r t b - vecMin (fun b' => colCum u r 0 b')) =
        (r.q (t + 1)) b * colCum u r t b -
          (r.q (t + 1)) b * vecMin (fun b' => colCum u r 0 b') := by
      intro b; ring
    rw [Finset.sum_congr rfl (fun b _ => hsplit b), Finset.sum_sub_distrib, ← Finset.sum_mul,
      (r.q (t + 1)).sum_one, one_mul]
  rw [hsum]
  ring

lemma runApproxSystem_rowErr_le [Nonempty A] [Nonempty B]
    (r : SelfPlayRun u) (hH : HistoricalOpponentCondition u r) (t : ℕ) :
    rowErr (runApproxSystem (u := u) r) t ≤ ((t : ℝ) + 1) * roundErr r t := by
  rw [runApproxSystem_rowErr]
  have hE : 0 ≤ ((t : ℝ) + 1) * roundErr r t :=
    mul_nonneg (by positivity) (roundErr_nonneg r t)
  have hmaxle : vecMax (fun a => rowCum u r t a) ≤
      (∑ a, r.p (t + 1) a * rowCum u r t a) + ((t : ℝ) + 1) * roundErr r t := by
    apply vecMax_le
    intro a
    have := rowCum_le_sum u r hH t a
    linarith
  linarith

lemma runApproxSystem_colErr_le [Nonempty A] [Nonempty B]
    (r : SelfPlayRun u) (hH : HistoricalOpponentCondition u r) (t : ℕ) :
    colErr (runApproxSystem (u := u) r) t ≤ ((t : ℝ) + 1) * roundErr r t := by
  rw [runApproxSystem_colErr]
  have hE : 0 ≤ ((t : ℝ) + 1) * roundErr r t :=
    mul_nonneg (by positivity) (roundErr_nonneg r t)
  have hall : ∀ b, (∑ b', r.q (t + 1) b' * colCum u r t b') -
      ((t : ℝ) + 1) * roundErr r t ≤ colCum u r t b := by
    intro b
    have := sum_le_colCum u r hH t b
    linarith
  have hmin := le_vecMin (fun b => colCum u r t b) hall
  linarith

lemma dualityGap_eq_gapAt_runApproxSystem [Nonempty A] [Nonempty B]
    (r : SelfPlayRun u) (t : ℕ) :
    dualityGap u r t = gapAt (runApproxSystem (u := u) r) t + dualityGap u r 0 := by
  have hrowmax : ∀ s, rowMax u r s = vecMax (fun a => rowCum u r s a) := by
    intro s; unfold rowMax vecMax; rfl
  have hcolmin : ∀ s, colMin u r s = vecMin (fun b => colCum u r s b) := by
    intro s; unfold colMin vecMin; rfl
  have hgap : ∀ s, dualityGap u r s =
      vecMax (fun a => rowCum u r s a) - vecMin (fun b => colCum u r s b) := by
    intro s; unfold dualityGap; rw [hrowmax s, hcolmin s]
  rw [hgap t, hgap 0]
  unfold gapAt
  dsimp [runApproxSystem]
  rw [vecMax_sub_const, vecMin_sub_const]
  ring

lemma exists_eventually_errBound
    (r : SelfPlayRun u)
    (hround : ∀ η > 0, ∃ T : ℕ, ∀ t ≥ T, roundErr r t ≤ η)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N1 : ℕ, ∀ N ≥ N1, ∀ t < N,
      ((t : ℝ) + 1) * roundErr r t ≤ δ * (N : ℝ) := by
  obtain ⟨T0, hT0⟩ := hround (δ / 2) (by linarith)
  let Csum : ℝ := ∑ t ∈ Finset.range T0, ((t : ℝ) + 1) * roundErr r t
  have hCsum_nonneg : 0 ≤ Csum := by
    dsimp [Csum]
    exact Finset.sum_nonneg (fun t _ =>
      mul_nonneg (by positivity) (roundErr_nonneg r t))
  obtain ⟨Nbig, hNbig⟩ := exists_nat_gt (2 * Csum / δ)
  refine ⟨max T0 Nbig, ?_⟩
  intro N hN t ht
  have hNbig_le : Nbig ≤ N := le_trans (le_max_right _ _) hN
  by_cases htT : t < T0
  · have hmem : t ∈ Finset.range T0 := Finset.mem_range.mpr htT
    have hterm : ((t : ℝ) + 1) * roundErr r t ≤ Csum := by
      have hnonneg : ∀ s ∈ Finset.range T0,
          0 ≤ ((s : ℝ) + 1) * roundErr r s :=
        fun s _ => mul_nonneg (by positivity) (roundErr_nonneg r s)
      exact Finset.single_le_sum hnonneg hmem
    have hCN : Csum ≤ δ * (N : ℝ) / 2 := by
      have hNbigR : (Nbig : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNbig_le
      have h2 : 2 * Csum / δ < (N : ℝ) := lt_of_lt_of_le hNbig hNbigR
      have h3 : 2 * Csum < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp h2
      linarith
    linarith
  · have ht0 : T0 ≤ t := le_of_not_gt htT
    have hround_t : roundErr r t ≤ δ / 2 := hT0 t ht0
    have htN : (t : ℝ) + 1 ≤ (N : ℝ) := by
      have hnat : t + 1 ≤ N := Nat.succ_le_of_lt ht
      exact_mod_cast hnat
    have hpos : 0 ≤ (t : ℝ) + 1 := by positivity
    calc ((t : ℝ) + 1) * roundErr r t
        ≤ ((t : ℝ) + 1) * (δ / 2) := mul_le_mul_of_nonneg_left hround_t hpos
      _ ≤ (N : ℝ) * (δ / 2) := mul_le_mul_of_nonneg_right htN (by linarith)
      _ = δ * (N : ℝ) / 2 := by ring
      _ ≤ δ * (N : ℝ) := by
          have hδN : 0 ≤ δ * (N : ℝ) :=
            mul_nonneg (le_of_lt hδ) (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)
          linarith

theorem dualityGapTendstoZero_of_roundErr
    (r : SelfPlayRun u) (hH : HistoricalOpponentCondition u r)
    (hround : ∀ η > 0, ∃ T : ℕ, ∀ t ≥ T, roundErr r t ≤ η) :
    DualityGapTendstoZero u r := by
  classical
  letI : Nonempty A := nonempty_left_of_run r
  letI : Nonempty B := nonempty_right_of_run r
  intro ε hε
  let d : ℕ := Fintype.card A + Fintype.card B
  have hcard : Fintype.card A + Fintype.card B = d := rfl
  obtain ⟨δ0, hδ0, N0d, hFH⟩ :=
    finite_horizon_bound d (u := u) hcard (ε / 2) (by linarith)
  let δ : ℝ := min δ0 1
  have hδpos : 0 < δ := lt_min hδ0 (by norm_num)
  have hδle0 : δ ≤ δ0 := min_le_left _ _
  obtain ⟨Nerr, hNerr⟩ := exists_eventually_errBound r hround δ hδpos
  let C0 : ℝ := dualityGap u r 0
  have hC0_nonneg : 0 ≤ C0 := dualityGap_nonneg u r 0
  obtain ⟨Ngap, hNgap⟩ := exists_nat_gt (2 * C0 / ε)
  let Nstart : ℕ := max N0d (max Nerr Ngap)
  refine ⟨Nstart, ?_⟩
  intro t ht
  have hN0d_le : N0d ≤ t := le_trans (le_max_left _ _) ht
  have hNrest : max Nerr Ngap ≤ t := le_trans (le_max_right _ _) ht
  have hNerr_le : Nerr ≤ t := le_trans (le_max_left _ _) hNrest
  have hNgap_le : Ngap ≤ t := le_trans (le_max_right _ _) hNrest
  let S : ApproxSystem u := runApproxSystem (u := u) r
  have hErr : ErrBound S t δ := by
    intro s hs
    have hE := hNerr t hNerr_le s hs
    constructor
    · exact le_trans (runApproxSystem_rowErr_le r hH s) hE
    · exact le_trans (runApproxSystem_colErr_le r hH s) hE
  have hgap := hFH δ hδpos hδle0 t hN0d_le S hErr
  have heq := dualityGap_eq_gapAt_runApproxSystem r t
  have hC0_bound : C0 ≤ ε * ((t : ℝ) + 1) / 2 := by
    have hNbigR : (Ngap : ℝ) ≤ (t : ℝ) := by exact_mod_cast hNgap_le
    have h2 : 2 * C0 / ε < (t : ℝ) := lt_of_lt_of_le hNgap hNbigR
    have h3 : 2 * C0 < (t : ℝ) * ε := (div_lt_iff₀ hε).mp h2
    have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith
  calc dualityGap u r t = gapAt S t + C0 := heq
    _ ≤ (ε / 2) * (t : ℝ) + ε * ((t : ℝ) + 1) / 2 :=
        add_le_add hgap hC0_bound
    _ ≤ ε * ((t : ℝ) + 1) := by
        have hval : (ε / 2) * (t : ℝ) + ε * ((t : ℝ) + 1) / 2 =
            ε * (t : ℝ) + ε / 2 := by ring
        rw [hval]
        nlinarith [hε]

end RunBridge

theorem conjecture5 {A B : Type*} [Fintype A] [Fintype B]
    (u : A → B → ℝ) (r : SelfPlayRun u) : Conjecture5 u r := by
  unfold Conjecture5
  intro h1 h2 h3 h4
  apply convergesToEpsNash_of_dualityGap u r
  apply dualityGapTendstoZero_of_roundErr r h4
  intro η hη
  exact roundErr_eventually_le r h2 h3 h4 hη


end DeepSelfPlay
