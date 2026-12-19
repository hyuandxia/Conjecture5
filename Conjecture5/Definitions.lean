import Mathlib

open scoped BigOperators
open Finset

namespace DeepSelfPlay

section Mixing

variable {X : Type*} [Fintype X]

structure Mix (X : Type*) [Fintype X] where
  prob : X → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : ∑ x, prob x = 1

instance (X : Type*) [Fintype X] : CoeFun (Mix X) (fun _ => X → ℝ) :=
  ⟨Mix.prob⟩

@[ext] theorem Mix.ext {p q : Mix X} (h : ∀ x, p x = q x) : p = q := by
  cases p
  cases q
  congr 1
  funext x
  exact h x

noncomputable def Mix.pure (a : X) : Mix X :=
  letI : DecidableEq X := Classical.decEq X
  { prob := fun x => if x = a then (1 : ℝ) else 0
    nonneg := by intro x; split_ifs <;> norm_num
    sum_one := by simp }

noncomputable def Mix.avg {n : ℕ} (f : Fin (n + 1) → Mix X) : Mix X where
  prob x := (∑ i : Fin (n + 1), f i x) / (n + 1 : ℕ)
  nonneg x :=
    div_nonneg (Finset.sum_nonneg (fun i _ => (f i).nonneg x))
      (Nat.cast_nonneg (n + 1))
  sum_one := by
    rw [← Finset.sum_div]
    have hsum : ∀ i : Fin (n + 1), ∑ x, f i x = 1 := fun i => (f i).sum_one
    calc
      (∑ x, ∑ i : Fin (n + 1), f i x) / (n + 1 : ℕ)
          = (∑ i : Fin (n + 1), ∑ x, f i x) / (n + 1 : ℕ) := by
              rw [Finset.sum_comm]
      _ = (∑ _i : Fin (n + 1), (1 : ℝ)) / (n + 1 : ℕ) := by
              simp [hsum]
      _ = 1 := by
              simp [Finset.sum_const, nsmul_eq_mul]
              positivity

noncomputable def avgPrefix (s : ℕ → Mix X) (t : ℕ) : Mix X :=
  Mix.avg (n := t) (fun i : Fin (t + 1) => s i)

end Mixing

section GameTheory

variable {A B : Type*} [Fintype A] [Fintype B]

def payoff (u : A → B → ℝ) (p : Mix A) (q : Mix B) : ℝ :=
  ∑ a, ∑ b, p a * q b * u a b

theorem payoff_pure_left (u : A → B → ℝ) (a : A) (q : Mix B) :
    payoff u (Mix.pure a) q = ∑ b, q b * u a b := by
  unfold payoff
  simp [Mix.pure]

theorem payoff_pure_right (u : A → B → ℝ) (p : Mix A) (b : B) :
    payoff u p (Mix.pure b) = ∑ a, p a * u a b := by
  unfold payoff
  simp [Mix.pure, mul_comm]

theorem payoff_eq_sum_pure_left (u : A → B → ℝ) (p' : Mix A) (q : Mix B) :
    payoff u p' q = ∑ a, p' a * payoff u (Mix.pure a) q := by
  have h : (∑ a, p' a * payoff u (Mix.pure a) q)
      = ∑ a, p' a * (∑ b, q b * u a b) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [payoff_pure_left]
  rw [h]
  unfold payoff
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

theorem payoff_eq_sum_pure_right (u : A → B → ℝ) (p : Mix A) (q' : Mix B) :
    payoff u p q' = ∑ b, q' b * payoff u p (Mix.pure b) := by
  have h : (∑ b, q' b * payoff u p (Mix.pure b))
      = ∑ b, q' b * (∑ a, p a * u a b) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [payoff_pure_right]
  rw [h]
  unfold payoff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  ring

def IsBestResponse1 (u : A → B → ℝ) (q : Mix B) (p : Mix A) : Prop :=
  ∀ p' : Mix A, payoff u p' q ≤ payoff u p q

def IsBestResponse2 (u : A → B → ℝ) (p : Mix A) (q : Mix B) : Prop :=
  ∀ q' : Mix B, payoff u p q ≤ payoff u p q'

def IsEtaBestResponse1 (u : A → B → ℝ) (q : Mix B) (p : Mix A) (η : ℝ) : Prop :=
  ∀ p' : Mix A, payoff u p' q ≤ payoff u p q + η

def IsEtaBestResponse2 (u : A → B → ℝ) (p : Mix A) (q : Mix B) (η : ℝ) : Prop :=
  ∀ q' : Mix B, payoff u p q ≤ payoff u p q' + η

def IsNash (u : A → B → ℝ) (p : Mix A) (q : Mix B) : Prop :=
  IsBestResponse1 u q p ∧ IsBestResponse2 u p q

def IsEpsNash (u : A → B → ℝ) (ε : ℝ) (p : Mix A) (q : Mix B) : Prop :=
  IsEtaBestResponse1 u q p ε ∧ IsEtaBestResponse2 u p q ε

theorem isEtaBestResponse1_of_pure {u : A → B → ℝ} {ε : ℝ} {p : Mix A} {q : Mix B}
    (h : ∀ a : A, payoff u (Mix.pure a) q ≤ payoff u p q + ε) :
    IsEtaBestResponse1 u q p ε := by
  intro p'
  rw [payoff_eq_sum_pure_left u p' q]
  calc ∑ a, p' a * payoff u (Mix.pure a) q
      ≤ ∑ a, p' a * (payoff u p q + ε) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        exact mul_le_mul_of_nonneg_left (h a) (p'.nonneg a)
    _ = (∑ a, p' a) * (payoff u p q + ε) := by rw [Finset.sum_mul]
    _ = payoff u p q + ε := by rw [p'.sum_one]; ring

theorem isEtaBestResponse2_of_pure {u : A → B → ℝ} {ε : ℝ} {p : Mix A} {q : Mix B}
    (h : ∀ b : B, payoff u p q ≤ payoff u p (Mix.pure b) + ε) :
    IsEtaBestResponse2 u p q ε := by
  intro q'
  rw [payoff_eq_sum_pure_right u p q']
  calc payoff u p q
      = (∑ b, q' b) * payoff u p q := by rw [q'.sum_one, one_mul]
    _ = ∑ b, q' b * payoff u p q := by rw [Finset.sum_mul]
    _ ≤ ∑ b, q' b * (payoff u p (Mix.pure b) + ε) := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        exact mul_le_mul_of_nonneg_left (h b) (q'.nonneg b)
    _ = ∑ b, q' b * payoff u p (Mix.pure b) + (∑ b, q' b) * ε := by
        have hsplit : ∀ b, q' b * (payoff u p (Mix.pure b) + ε)
            = q' b * payoff u p (Mix.pure b) + q' b * ε := fun b => by ring
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = ∑ b, q' b * payoff u p (Mix.pure b) + ε := by rw [q'.sum_one, one_mul]

def UniqueNash (u : A → B → ℝ) : Prop :=
  ∃ x : Mix A × Mix B, IsNash u x.1 x.2 ∧
    ∀ y : Mix A × Mix B, IsNash u y.1 y.2 → y = x

theorem isNash_iff_isEpsNash_zero (u : A → B → ℝ) (p : Mix A) (q : Mix B) :
    IsNash u p q ↔ IsEpsNash u 0 p q := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun p' => by linarith [h1 p'], fun q' => by linarith [h2 q']⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun p' => by linarith [h1 p'], fun q' => by linarith [h2 q']⟩

theorem IsNash.isEpsNash {u : A → B → ℝ} {p : Mix A} {q : Mix B} {ε : ℝ}
    (h : IsNash u p q) (hε : 0 ≤ ε) : IsEpsNash u ε p q :=
  ⟨fun p' => le_trans (h.1 p') (le_add_of_nonneg_right hε),
   fun q' => le_trans (h.2 q') (le_add_of_nonneg_right hε)⟩

theorem IsEpsNash.mono {u : A → B → ℝ} {p : Mix A} {q : Mix B} {ε ε' : ℝ}
    (h : IsEpsNash u ε p q) (hε : ε ≤ ε') : IsEpsNash u ε' p q :=
  ⟨fun p' => by linarith [h.1 p'], fun q' => by linarith [h.2 q']⟩

end GameTheory

section AverageLinearity

variable {A B : Type*} [Fintype A] [Fintype B]

theorem payoff_avgP (u : A → B → ℝ) {n : ℕ} (f : Fin (n + 1) → Mix A) (q : Mix B) :
    payoff u (Mix.avg f) q = (∑ t : Fin (n + 1), payoff u (f t) q) / (n + 1) := by
  unfold payoff Mix.avg
  simp_rw [div_mul_eq_mul_div]
  conv_lhs =>
    enter [2, a]
    rw [← Finset.sum_div]
  conv_lhs =>
    rw [← Finset.sum_div]
  congr 1
  calc
    (∑ a, ∑ b, (∑ t : Fin (n + 1), f t a) * q b * u a b)
        = ∑ a, ∑ b, ∑ t : Fin (n + 1), f t a * q b * u a b := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ a, ∑ t : Fin (n + 1), ∑ b, f t a * q b * u a b := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm]
    _ = ∑ t : Fin (n + 1), ∑ a, ∑ b, f t a * q b * u a b := by
            rw [Finset.sum_comm]
  · push_cast
    ring

theorem payoff_avgQ (u : A → B → ℝ) (p : Mix A) {n : ℕ} (g : Fin (n + 1) → Mix B) :
    payoff u p (Mix.avg g) = (∑ t : Fin (n + 1), payoff u p (g t)) / (n + 1) := by
  unfold payoff Mix.avg
  simp_rw [← mul_div_assoc]
  simp_rw [div_mul_eq_mul_div]
  conv_lhs =>
    enter [2, a]
    rw [← Finset.sum_div]
  conv_lhs =>
    rw [← Finset.sum_div]
  congr 1
  calc
    (∑ a, ∑ b, p a * (∑ t : Fin (n + 1), g t b) * u a b)
        = ∑ a, ∑ b, ∑ t : Fin (n + 1), p a * g t b * u a b := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a, ∑ t : Fin (n + 1), ∑ b, p a * g t b * u a b := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_comm]
    _ = ∑ t : Fin (n + 1), ∑ a, ∑ b, p a * g t b * u a b := by
            rw [Finset.sum_comm]
  · push_cast
    ring

end AverageLinearity

section SelfPlay

variable {A B : Type*} [Fintype A] [Fintype B]
variable {u : A → B → ℝ}

structure SelfPlayRun (u : A → B → ℝ) where
  p : ℕ → Mix A
  q : ℕ → Mix B
  oppP : ℕ → Mix A
  oppQ : ℕ → Mix B
  depth : ℕ → ℕ
  netErr : ℕ → ℝ
  mctsErr : ℕ → ℝ
  histErr : ℕ → ℝ
  netErr_nonneg : ∀ t, 0 ≤ netErr t
  mctsErr_nonneg : ∀ t, 0 ≤ mctsErr t
  histErr_nonneg : ∀ t, 0 ≤ histErr t
  update1 : ∀ t : ℕ, ∀ p' : Mix A,
    payoff u p' (oppQ t) ≤
      payoff u (p (t + 1)) (oppQ t) + netErr (t + 1) + mctsErr (depth (t + 1)) + histErr t
  update2 : ∀ t : ℕ, ∀ q' : Mix B,
    payoff u (oppP t) (q (t + 1)) ≤
      payoff u (oppP t) q' + netErr (t + 1) + mctsErr (depth (t + 1)) + histErr t

noncomputable def histP (r : SelfPlayRun u) (t : ℕ) : Mix A := avgPrefix r.p t

noncomputable def histQ (r : SelfPlayRun u) (t : ℕ) : Mix B := avgPrefix r.q t

def Condition1 (u : A → B → ℝ) : Prop := UniqueNash u

def HasUniversalApproximation (u : A → B → ℝ)
    (NetA : ℕ → Set (Mix A)) (NetB : ℕ → Set (Mix B)) : Prop :=
  (∀ η > 0, ∃ W : ℕ, ∀ p : Mix A, ∃ p' ∈ NetA W, ∀ q : Mix B,
      |payoff u p' q - payoff u p q| ≤ η) ∧
  (∀ η > 0, ∃ W : ℕ, ∀ q : Mix B, ∃ q' ∈ NetB W, ∀ p : Mix A,
      |payoff u p q' - payoff u p q| ≤ η)

def CapacityCondition (u : A → B → ℝ) (r : SelfPlayRun u) : Prop :=
  (∀ η > 0, ∃ T : ℕ, ∀ t ≥ T, r.netErr t ≤ η) ∧
  ∃ NetA : ℕ → Set (Mix A), ∃ NetB : ℕ → Set (Mix B),
    HasUniversalApproximation u NetA NetB

def MCTSCondition (r : SelfPlayRun u) : Prop :=
  (∀ η > 0, ∃ D : ℕ, ∀ d ≥ D, r.mctsErr d ≤ η) ∧
  (∀ D : ℕ, ∃ T : ℕ, ∀ t ≥ T, D ≤ r.depth t) ∧
  ∃ c k : ℕ, 0 < c ∧ ∀ t, r.depth t ≤ c * (t + 1) ^ k

def HistoricalOpponentCondition (u : A → B → ℝ) (r : SelfPlayRun u) : Prop :=
  (∀ t : ℕ,
      (∀ q : Mix B, |payoff u (r.oppP t) q - payoff u (histP r t) q| ≤ r.histErr t) ∧
      (∀ p : Mix A, |payoff u p (r.oppQ t) - payoff u p (histQ r t)| ≤ r.histErr t)) ∧
  (∀ η > 0, ∃ T : ℕ, ∀ t ≥ T, r.histErr t ≤ η)

def HasAvgRegret1 (u : A → B → ℝ) (r : SelfPlayRun u) (T : ℕ) (δ : ℝ) : Prop :=
  ∀ p' : Mix A,
    (∑ t : Fin (T + 1), payoff u p' (r.q t)) / ((T : ℝ) + 1) ≤
      (∑ t : Fin (T + 1), payoff u (r.p t) (r.q t)) / ((T : ℝ) + 1) + δ

def HasAvgRegret2 (u : A → B → ℝ) (r : SelfPlayRun u) (T : ℕ) (δ : ℝ) : Prop :=
  ∀ q' : Mix B,
    (∑ t : Fin (T + 1), payoff u (r.p t) (r.q t)) / ((T : ℝ) + 1) ≤
      (∑ t : Fin (T + 1), payoff u (r.p t) q') / ((T : ℝ) + 1) + δ

theorem payoff_histP (u : A → B → ℝ) (r : SelfPlayRun u) (T : ℕ) (q : Mix B) :
    payoff u (histP r T) q =
      (∑ t : Fin (T + 1), payoff u (r.p t) q) / ((T : ℝ) + 1) := by
  unfold histP avgPrefix
  exact payoff_avgP u (fun i : Fin (T + 1) => r.p i) q

theorem payoff_histQ (u : A → B → ℝ) (r : SelfPlayRun u) (T : ℕ) (p : Mix A) :
    payoff u p (histQ r T) =
      (∑ t : Fin (T + 1), payoff u p (r.q t)) / ((T : ℝ) + 1) := by
  unfold histQ avgPrefix
  exact payoff_avgQ u p (fun i : Fin (T + 1) => r.q i)

lemma payoff_histQ_succ (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (p : Mix A) :
    ((t : ℝ) + 2) * payoff u p (histQ r (t + 1)) =
      ((t : ℝ) + 1) * payoff u p (histQ r t) + payoff u p (r.q (t + 1)) := by
  rw [payoff_histQ, payoff_histQ]
  have hsum : (∑ s : Fin ((t + 1) + 1), payoff u p (r.q s))
      = (∑ s : Fin (t + 1), payoff u p (r.q s)) + payoff u p (r.q (t + 1)) := by
    rw [Fin.sum_univ_castSucc]
    simp
  rw [hsum]
  push_cast
  have hden : (t : ℝ) + 1 + 1 = (t : ℝ) + 2 := by ring
  rw [hden]
  have h2 : ((t : ℝ) + 2) ≠ 0 := by positivity
  have h1 : ((t : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h1]

lemma payoff_histP_succ (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (q : Mix B) :
    ((t : ℝ) + 2) * payoff u (histP r (t + 1)) q =
      ((t : ℝ) + 1) * payoff u (histP r t) q + payoff u (r.p (t + 1)) q := by
  rw [payoff_histP, payoff_histP]
  have hsum : (∑ s : Fin ((t + 1) + 1), payoff u (r.p s) q)
      = (∑ s : Fin (t + 1), payoff u (r.p s) q) + payoff u (r.p (t + 1)) q := by
    rw [Fin.sum_univ_castSucc]
    simp
  rw [hsum]
  push_cast
  have hden : (t : ℝ) + 1 + 1 = (t : ℝ) + 2 := by ring
  rw [hden]
  have h2 : ((t : ℝ) + 2) ≠ 0 := by positivity
  have h1 : ((t : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h1]

lemma histQ_zero (r : SelfPlayRun u) : histQ r 0 = r.q 0 := by
  apply Mix.ext
  intro b
  simp [histQ, avgPrefix, Mix.avg]

lemma histP_zero (r : SelfPlayRun u) : histP r 0 = r.p 0 := by
  apply Mix.ext
  intro a
  simp [histP, avgPrefix, Mix.avg]

noncomputable def totalPayoff (u : A → B → ℝ) (r : SelfPlayRun u) (T : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (T + 1), payoff u (r.p s) (r.q s)

lemma totalPayoff_succ (u : A → B → ℝ) (r : SelfPlayRun u) (T : ℕ) :
    totalPayoff u r (T + 1) =
      totalPayoff u r T + payoff u (r.p (T + 1)) (r.q (T + 1)) := by
  unfold totalPayoff
  rw [Finset.sum_range_succ]

lemma totalPayoff_eq (u : A → B → ℝ) (r : SelfPlayRun u) (T : ℕ) :
    totalPayoff u r T =
      ((T : ℝ) + 1) * payoff u (r.p T) (histQ r T) +
        ∑ s ∈ Finset.range T,
          ((s : ℝ) + 1) *
            (payoff u (r.p s) (histQ r s) - payoff u (r.p (s + 1)) (histQ r s)) := by
  induction T with
  | zero => simp [totalPayoff, histQ_zero]
  | succ T ih =>
      rw [totalPayoff_succ, ih, Finset.sum_range_succ]
      have h := payoff_histQ_succ u r T (r.p (T + 1))
      push_cast at h ⊢
      linear_combination -h

lemma totalPayoff_eq_right (u : A → B → ℝ) (r : SelfPlayRun u) (T : ℕ) :
    totalPayoff u r T =
      ((T : ℝ) + 1) * payoff u (histP r T) (r.q T) +
        ∑ s ∈ Finset.range T,
          ((s : ℝ) + 1) *
            (payoff u (histP r s) (r.q s) - payoff u (histP r s) (r.q (s + 1))) := by
  induction T with
  | zero => simp [totalPayoff, histP_zero]
  | succ T ih =>
      rw [totalPayoff_succ, ih, Finset.sum_range_succ]
      have h := payoff_histP_succ u r T (r.q (T + 1))
      push_cast at h ⊢
      linear_combination -h

theorem isEpsNash_of_avgRegret (u : A → B → ℝ) (r : SelfPlayRun u) {T : ℕ} {δ : ℝ}
    (h1 : HasAvgRegret1 u r T δ) (h2 : HasAvgRegret2 u r T δ) :
    IsEpsNash u (2 * δ) (histP r T) (histQ r T) := by
  constructor
  · intro p'
    have h1p := h1 p'
    have h2bar := h2 (histQ r T)
    have hqbar := payoff_histP u r T (histQ r T)
    have hMle :
        (∑ t : Fin (T + 1), payoff u (r.p t) (r.q t)) / ((T : ℝ) + 1) ≤
          payoff u (histP r T) (histQ r T) + δ := by
      calc
        (∑ t : Fin (T + 1), payoff u (r.p t) (r.q t)) / ((T : ℝ) + 1)
            ≤ (∑ t : Fin (T + 1), payoff u (r.p t) (histQ r T)) / ((T : ℝ) + 1) + δ :=
                h2bar
        _ = payoff u (histP r T) (histQ r T) + δ := by rw [hqbar]
    calc
      payoff u p' (histQ r T)
          = (∑ t : Fin (T + 1), payoff u p' (r.q t)) / ((T : ℝ) + 1) :=
              payoff_histQ u r T p'
      _ ≤ (∑ t : Fin (T + 1), payoff u (r.p t) (r.q t)) / ((T : ℝ) + 1) + δ := h1p
      _ ≤ payoff u (histP r T) (histQ r T) + δ + δ := by linarith [hMle]
      _ = payoff u (histP r T) (histQ r T) + 2 * δ := by ring
  · intro q'
    have h1bar := h1 (histP r T)
    have h2q := h2 q'
    have hqbar := payoff_histQ u r T (histP r T)
    have hle :
        payoff u (histP r T) (histQ r T) ≤
          (∑ t : Fin (T + 1), payoff u (r.p t) (r.q t)) / ((T : ℝ) + 1) + δ := by
      calc
        payoff u (histP r T) (histQ r T)
            = (∑ t : Fin (T + 1), payoff u (histP r T) (r.q t)) / ((T : ℝ) + 1) :=
                hqbar
        _ ≤ (∑ t : Fin (T + 1), payoff u (r.p t) (r.q t)) / ((T : ℝ) + 1) + δ :=
                h1bar
    have hq' := payoff_histP u r T q'
    calc
      payoff u (histP r T) (histQ r T)
          ≤ (∑ t : Fin (T + 1), payoff u (r.p t) (r.q t)) / ((T : ℝ) + 1) + δ := hle
      _ ≤ (∑ t : Fin (T + 1), payoff u (r.p t) q') / ((T : ℝ) + 1) + δ + δ := by
            linarith [h2q]
      _ = payoff u (histP r T) q' + 2 * δ := by rw [hq']; ring
noncomputable def roundErr (r : SelfPlayRun u) (t : ℕ) : ℝ :=
  r.netErr (t + 1) + r.mctsErr (r.depth (t + 1)) + 3 * r.histErr t

lemma roundErr_nonneg (r : SelfPlayRun u) (t : ℕ) : 0 ≤ roundErr r t := by
  unfold roundErr
  have h1 := r.netErr_nonneg (t + 1)
  have h2 := r.mctsErr_nonneg (r.depth (t + 1))
  have h3 := r.histErr_nonneg t
  linarith

lemma mctsErr_depth_eventually_le (r : SelfPlayRun u) (hM : MCTSCondition r)
    {η : ℝ} (hη : 0 < η) :
    ∃ T : ℕ, ∀ t ≥ T, r.mctsErr (r.depth (t + 1)) ≤ η := by
  obtain ⟨h1, h2, _h3⟩ := hM
  obtain ⟨D, hD⟩ := h1 η hη
  obtain ⟨T, hT⟩ := h2 D
  refine ⟨T, fun t ht => ?_⟩
  have hdt : D ≤ r.depth (t + 1) := hT (t + 1) (by omega)
  exact hD (r.depth (t + 1)) hdt

lemma roundErr_eventually_le (r : SelfPlayRun u)
    (hC : CapacityCondition u r) (hM : MCTSCondition r)
    (hH : HistoricalOpponentCondition u r) {η : ℝ} (hη : 0 < η) :
    ∃ T : ℕ, ∀ t ≥ T, roundErr r t ≤ η := by
  have hη5 : 0 < η / 5 := by linarith
  obtain ⟨hnet, _⟩ := hC
  obtain ⟨_, hhist⟩ := hH
  obtain ⟨T1, hT1⟩ := hnet (η / 5) hη5
  obtain ⟨T2, hT2⟩ := mctsErr_depth_eventually_le r hM hη5
  obtain ⟨T3, hT3⟩ := hhist (η / 5) hη5
  refine ⟨max T1 (max T2 T3), fun t ht => ?_⟩
  have ht1 : T1 ≤ t + 1 := le_trans (le_max_left _ _) (le_trans ht (Nat.le_succ t))
  have ht2 : T2 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have ht3 : T3 ≤ t := by
    exact le_trans (le_trans (le_max_right T2 T3) (le_max_right T1 (max T2 T3))) ht
  have hb1 : r.netErr (t + 1) ≤ η / 5 := hT1 (t + 1) ht1
  have hb2 : r.mctsErr (r.depth (t + 1)) ≤ η / 5 := hT2 t ht2
  have hb3 : r.histErr t ≤ η / 5 := hT3 t ht3
  unfold roundErr
  linarith

lemma br_histQ (r : SelfPlayRun u) (hH : HistoricalOpponentCondition u r)
    (t : ℕ) (p' : Mix A) :
    payoff u p' (histQ r t) ≤
      payoff u (r.p (t + 1)) (histQ r t) + roundErr r t := by
  have hupd := r.update1 t p'
  have hH1 := hH.1 t
  have ha : |payoff u p' (r.oppQ t) - payoff u p' (histQ r t)| ≤ r.histErr t := hH1.2 p'
  have hb : |payoff u (r.p (t + 1)) (r.oppQ t) -
      payoff u (r.p (t + 1)) (histQ r t)| ≤ r.histErr t := hH1.2 (r.p (t + 1))
  have ha' : payoff u p' (histQ r t) ≤ payoff u p' (r.oppQ t) + r.histErr t := by
    have := (abs_le.mp ha).1; linarith
  have hb' : payoff u (r.p (t + 1)) (r.oppQ t) ≤
      payoff u (r.p (t + 1)) (histQ r t) + r.histErr t := by
    have := (abs_le.mp hb).2; linarith
  have hmc := r.mctsErr_nonneg (r.depth (t + 1))
  unfold roundErr
  linarith

lemma br_histP (r : SelfPlayRun u) (hH : HistoricalOpponentCondition u r)
    (t : ℕ) (q' : Mix B) :
    payoff u (histP r t) (r.q (t + 1)) ≤
      payoff u (histP r t) q' + roundErr r t := by
  have hupd := r.update2 t q'
  have hH1 := hH.1 t
  have ha : |payoff u (r.oppP t) (r.q (t + 1)) -
      payoff u (histP r t) (r.q (t + 1))| ≤ r.histErr t := hH1.1 (r.q (t + 1))
  have hb : |payoff u (r.oppP t) q' - payoff u (histP r t) q'| ≤ r.histErr t := hH1.1 q'
  have ha' : payoff u (histP r t) (r.q (t + 1)) ≤
      payoff u (r.oppP t) (r.q (t + 1)) + r.histErr t := by
    have := (abs_le.mp ha).1; linarith
  have hb' : payoff u (r.oppP t) q' ≤ payoff u (histP r t) q' + r.histErr t := by
    have := (abs_le.mp hb).2; linarith
  have hmc := r.mctsErr_nonneg (r.depth (t + 1))
  unfold roundErr
  linarith


noncomputable def rowCum (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (a : A) : ℝ :=
  ((t : ℝ) + 1) * payoff u (Mix.pure a) (histQ r t)

noncomputable def colCum (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (b : B) : ℝ :=
  ((t : ℝ) + 1) * payoff u (histP r t) (Mix.pure b)

lemma rowCum_eq_sum_range (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (a : A) :
    rowCum u r t a =
      ∑ s ∈ Finset.range (t + 1), payoff u (Mix.pure a) (r.q s) := by
  unfold rowCum
  rw [payoff_histQ]
  have hpos : ((t : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpos]
  exact Fin.sum_univ_eq_sum_range (fun s => payoff u (Mix.pure a) (r.q s)) (t + 1)

lemma colCum_eq_sum_range (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (b : B) :
    colCum u r t b =
      ∑ s ∈ Finset.range (t + 1), payoff u (r.p s) (Mix.pure b) := by
  unfold colCum
  rw [payoff_histP]
  have hpos : ((t : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpos]
  exact Fin.sum_univ_eq_sum_range (fun s => payoff u (r.p s) (Mix.pure b)) (t + 1)

lemma rowCum_succ (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (a : A) :
    rowCum u r (t + 1) a =
      rowCum u r t a + payoff u (Mix.pure a) (r.q (t + 1)) := by
  rw [rowCum_eq_sum_range, rowCum_eq_sum_range, Finset.sum_range_succ]

lemma colCum_succ (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (b : B) :
    colCum u r (t + 1) b =
      colCum u r t b + payoff u (r.p (t + 1)) (Mix.pure b) := by
  rw [colCum_eq_sum_range, colCum_eq_sum_range, Finset.sum_range_succ]

noncomputable def uBound (u : A → B → ℝ) : ℝ :=
  ∑ a, ∑ b, |u a b|

lemma uBound_nonneg (u : A → B → ℝ) : 0 ≤ uBound u := by
  unfold uBound
  exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => abs_nonneg _))

lemma mix_prob_le_one {q : Mix B} (b : B) : q b ≤ 1 := by
  rw [← q.sum_one]
  exact Finset.single_le_sum (fun x _ => q.nonneg x) (Finset.mem_univ b)

lemma abs_payoff_pure_left_le (u : A → B → ℝ) (a : A) (q : Mix B) :
    |payoff u (Mix.pure a) q| ≤ ∑ b, |u a b| := by
  rw [payoff_pure_left]
  calc |∑ b, q b * u a b| ≤ ∑ b, |q b * u a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b, q b * |u a b| := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [abs_mul, abs_of_nonneg (q.nonneg b)]
    _ ≤ ∑ b, |u a b| := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        have h1 : 0 ≤ q b := q.nonneg b
        have h2 : q b ≤ 1 := mix_prob_le_one b
        nlinarith [abs_nonneg (u a b)]

lemma abs_payoff_pure_right_le (u : A → B → ℝ) (p : Mix A) (b : B) :
    |payoff u p (Mix.pure b)| ≤ ∑ a, |u a b| := by
  rw [payoff_pure_right]
  calc |∑ a, p a * u a b| ≤ ∑ a, |p a * u a b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, p a * |u a b| := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [abs_mul, abs_of_nonneg (p.nonneg a)]
    _ ≤ ∑ a, |u a b| := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have h1 : 0 ≤ p a := p.nonneg a
        have h2 : p a ≤ 1 := mix_prob_le_one a
        nlinarith [abs_nonneg (u a b)]

lemma abs_payoff_pure_left_le_uBound (u : A → B → ℝ) (a : A) (q : Mix B) :
    |payoff u (Mix.pure a) q| ≤ uBound u := by
  refine le_trans (abs_payoff_pure_left_le u a q) ?_
  unfold uBound
  have hterm : ∀ a' ∈ (Finset.univ : Finset A), 0 ≤ ∑ b, |u a' b| := by
    intro a' _
    exact Finset.sum_nonneg (fun b _ => abs_nonneg _)
  exact Finset.single_le_sum hterm (Finset.mem_univ a)

lemma abs_payoff_pure_right_le_uBound (u : A → B → ℝ) (p : Mix A) (b : B) :
    |payoff u p (Mix.pure b)| ≤ uBound u := by
  refine le_trans (abs_payoff_pure_right_le u p b) ?_
  unfold uBound
  calc ∑ a, |u a b| ≤ ∑ a, ∑ b', |u a b'| := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        have hterm : ∀ b' ∈ (Finset.univ : Finset B), 0 ≤ |u a b'| := fun b' _ => abs_nonneg _
        exact Finset.single_le_sum hterm (Finset.mem_univ b)
    _ = uBound u := rfl

lemma abs_rowCum_add_le (u : A → B → ℝ) (r : SelfPlayRun u) (t m : ℕ) (a : A) :
    |rowCum u r (t + m) a - rowCum u r t a| ≤ (m : ℝ) * uBound u := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep : rowCum u r (t + (m + 1)) a =
          rowCum u r (t + m) a + payoff u (Mix.pure a) (r.q (t + m + 1)) := by
        rw [← Nat.add_assoc, rowCum_succ]
      rw [hstep]
      have hsplit : rowCum u r (t + m) a + payoff u (Mix.pure a) (r.q (t + m + 1)) - rowCum u r t a
          = (rowCum u r (t + m) a - rowCum u r t a) + payoff u (Mix.pure a) (r.q (t + m + 1)) := by ring
      rw [hsplit]
      calc |(rowCum u r (t + m) a - rowCum u r t a) + payoff u (Mix.pure a) (r.q (t + m + 1))|
          ≤ |rowCum u r (t + m) a - rowCum u r t a| + |payoff u (Mix.pure a) (r.q (t + m + 1))| :=
              abs_add_le _ _
        _ ≤ (m : ℝ) * uBound u + uBound u := by
              exact add_le_add ih (abs_payoff_pure_left_le_uBound u a _)
        _ = ((m + 1 : ℕ) : ℝ) * uBound u := by push_cast; ring

lemma abs_colCum_add_le (u : A → B → ℝ) (r : SelfPlayRun u) (t m : ℕ) (b : B) :
    |colCum u r (t + m) b - colCum u r t b| ≤ (m : ℝ) * uBound u := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep : colCum u r (t + (m + 1)) b =
          colCum u r (t + m) b + payoff u (r.p (t + m + 1)) (Mix.pure b) := by
        rw [← Nat.add_assoc, colCum_succ]
      rw [hstep]
      have hsplit : colCum u r (t + m) b + payoff u (r.p (t + m + 1)) (Mix.pure b) - colCum u r t b
          = (colCum u r (t + m) b - colCum u r t b) + payoff u (r.p (t + m + 1)) (Mix.pure b) := by ring
      rw [hsplit]
      calc |(colCum u r (t + m) b - colCum u r t b) + payoff u (r.p (t + m + 1)) (Mix.pure b)|
          ≤ |colCum u r (t + m) b - colCum u r t b| + |payoff u (r.p (t + m + 1)) (Mix.pure b)| :=
              abs_add_le _ _
        _ ≤ (m : ℝ) * uBound u + uBound u := by
              exact add_le_add ih (abs_payoff_pure_right_le_uBound u _ b)
        _ = ((m + 1 : ℕ) : ℝ) * uBound u := by push_cast; ring

lemma payoff_mul_eq_sum_rowCum (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (p' : Mix A) :
    ((t : ℝ) + 1) * payoff u p' (histQ r t) =
      ∑ a, p' a * rowCum u r t a := by
  rw [payoff_eq_sum_pure_left u p' (histQ r t), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold rowCum
  ring

lemma payoff_mul_eq_sum_colCum (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (q' : Mix B) :
    ((t : ℝ) + 1) * payoff u (histP r t) q' =
      ∑ b, q' b * colCum u r t b := by
  rw [payoff_eq_sum_pure_right u (histP r t) q', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold colCum
  ring

lemma rowCum_le_sum (u : A → B → ℝ) (r : SelfPlayRun u)
    (hH : HistoricalOpponentCondition u r) (t : ℕ) (a : A) :
    rowCum u r t a ≤
      ∑ a', r.p (t + 1) a' * rowCum u r t a' + ((t : ℝ) + 1) * roundErr r t := by
  have h := br_histQ (u := u) r hH t (Mix.pure a)
  have hpos : 0 ≤ ((t : ℝ) + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hpos
  calc rowCum u r t a
      = ((t : ℝ) + 1) * payoff u (Mix.pure a) (histQ r t) := rfl
    _ ≤ ((t : ℝ) + 1) * (payoff u (r.p (t + 1)) (histQ r t) + roundErr r t) := hmul
    _ = ∑ a', r.p (t + 1) a' * rowCum u r t a' + ((t : ℝ) + 1) * roundErr r t := by
        rw [mul_add, payoff_mul_eq_sum_rowCum]

lemma sum_le_colCum (u : A → B → ℝ) (r : SelfPlayRun u)
    (hH : HistoricalOpponentCondition u r) (t : ℕ) (b : B) :
    ∑ b', r.q (t + 1) b' * colCum u r t b' ≤
      colCum u r t b + ((t : ℝ) + 1) * roundErr r t := by
  have h := br_histP (u := u) r hH t (Mix.pure b)
  have hpos : 0 ≤ ((t : ℝ) + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hpos
  calc ∑ b', r.q (t + 1) b' * colCum u r t b'
      = ((t : ℝ) + 1) * payoff u (histP r t) (r.q (t + 1)) := by
          rw [payoff_mul_eq_sum_colCum]
    _ ≤ ((t : ℝ) + 1) * (payoff u (histP r t) (Mix.pure b) + roundErr r t) := hmul
    _ = colCum u r t b + ((t : ℝ) + 1) * roundErr r t := by
        rw [mul_add]
        rfl

lemma nonempty_left_of_run (r : SelfPlayRun u) : Nonempty A := by
  by_contra h
  have : IsEmpty A := not_nonempty_iff.mp h
  have hsum := (r.p 0).sum_one
  simp at hsum

lemma nonempty_right_of_run (r : SelfPlayRun u) : Nonempty B := by
  by_contra h
  have : IsEmpty B := not_nonempty_iff.mp h
  have hsum := (r.q 0).sum_one
  simp at hsum

noncomputable def rowMax (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (nonempty_left_of_run r))
    (fun a => rowCum u r t a)

noncomputable def colMin (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (nonempty_right_of_run r))
    (fun b => colCum u r t b)

lemma rowCum_le_rowMax (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (a : A) :
    rowCum u r t a ≤ rowMax u r t :=
  Finset.le_sup' (fun a => rowCum u r t a) (Finset.mem_univ a)

lemma colMin_le_colCum (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (b : B) :
    colMin u r t ≤ colCum u r t b :=
  Finset.inf'_le (fun b => colCum u r t b) (Finset.mem_univ b)

lemma weighted_rowCum_eq_weighted_colCum (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) :
    (∑ a, histP r t a * rowCum u r t a) =
      (∑ b, histQ r t b * colCum u r t b) := by
  rw [← payoff_mul_eq_sum_rowCum u r t (histP r t),
      ← payoff_mul_eq_sum_colCum u r t (histQ r t)]

noncomputable def dualityGap (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) : ℝ :=
  rowMax u r t - colMin u r t

lemma dualityGap_nonneg (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) :
    0 ≤ dualityGap u r t := by
  unfold dualityGap
  have h1 : (∑ a, histP r t a * rowCum u r t a) ≤ rowMax u r t := by
    calc ∑ a, histP r t a * rowCum u r t a
        ≤ ∑ a, histP r t a * rowMax u r t := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          exact mul_le_mul_of_nonneg_left (rowCum_le_rowMax u r t a) ((histP r t).nonneg a)
      _ = rowMax u r t := by rw [← Finset.sum_mul, (histP r t).sum_one, one_mul]
  have h2 : colMin u r t ≤ ∑ b, histQ r t b * colCum u r t b := by
    calc colMin u r t = ∑ b, histQ r t b * colMin u r t := by
          rw [← Finset.sum_mul, (histQ r t).sum_one, one_mul]
      _ ≤ ∑ b, histQ r t b * colCum u r t b := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          exact mul_le_mul_of_nonneg_left (colMin_le_colCum u r t b) ((histQ r t).nonneg b)
  rw [weighted_rowCum_eq_weighted_colCum] at h1
  linarith

lemma rowCum_le_uBound_mul (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (a : A) :
    rowCum u r t a ≤ uBound u * ((t : ℝ) + 1) := by
  unfold rowCum
  have hle : payoff u (Mix.pure a) (histQ r t) ≤ uBound u :=
    (abs_le.mp (abs_payoff_pure_left_le_uBound u a (histQ r t))).2
  have hpos : 0 ≤ ((t : ℝ) + 1) := by positivity
  calc ((t : ℝ) + 1) * payoff u (Mix.pure a) (histQ r t)
      ≤ ((t : ℝ) + 1) * uBound u := mul_le_mul_of_nonneg_left hle hpos
    _ = uBound u * ((t : ℝ) + 1) := by ring

lemma neg_uBound_mul_le_colCum (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) (b : B) :
    -(uBound u * ((t : ℝ) + 1)) ≤ colCum u r t b := by
  unfold colCum
  have hle : -uBound u ≤ payoff u (histP r t) (Mix.pure b) :=
    (abs_le.mp (abs_payoff_pure_right_le_uBound u (histP r t) b)).1
  have hpos : 0 ≤ ((t : ℝ) + 1) := by positivity
  have hm := mul_le_mul_of_nonneg_right hle hpos
  calc -(uBound u * ((t : ℝ) + 1))
      = (-uBound u) * ((t : ℝ) + 1) := by ring
    _ ≤ payoff u (histP r t) (Mix.pure b) * ((t : ℝ) + 1) := hm
    _ = ((t : ℝ) + 1) * payoff u (histP r t) (Mix.pure b) := by ring

lemma rowMax_le_uBound_mul (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) :
    rowMax u r t ≤ uBound u * ((t : ℝ) + 1) := by
  unfold rowMax
  exact Finset.sup'_le (Finset.univ_nonempty_iff.mpr (nonempty_left_of_run r))
    (fun a => rowCum u r t a) (fun a _ => rowCum_le_uBound_mul u r t a)

lemma neg_uBound_mul_le_colMin (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) :
    -(uBound u * ((t : ℝ) + 1)) ≤ colMin u r t := by
  unfold colMin
  exact Finset.le_inf' (Finset.univ_nonempty_iff.mpr (nonempty_right_of_run r))
    (fun b => colCum u r t b) (fun b _ => neg_uBound_mul_le_colCum u r t b)

lemma dualityGap_le_two_uBound (u : A → B → ℝ) (r : SelfPlayRun u) (t : ℕ) :
    dualityGap u r t ≤ 2 * uBound u * ((t : ℝ) + 1) := by
  unfold dualityGap
  have h1 := rowMax_le_uBound_mul u r t
  have h2 := neg_uBound_mul_le_colMin u r t
  linarith

lemma rowCum_sub_colCum_le_dualityGap (u : A → B → ℝ) (r : SelfPlayRun u)
    (t : ℕ) (a : A) (b : B) :
    rowCum u r t a - colCum u r t b ≤ dualityGap u r t := by
  unfold dualityGap
  have h1 := rowCum_le_rowMax u r t a
  have h2 := colMin_le_colCum u r t b
  linarith

theorem isEpsNash_of_rowCum_sub_colCum (u : A → B → ℝ) (r : SelfPlayRun u)
    {ε : ℝ} {t : ℕ}
    (h : ∀ a : A, ∀ b : B,
      rowCum u r t a ≤ colCum u r t b + ε * ((t : ℝ) + 1)) :
    IsEpsNash u ε (histP r t) (histQ r t) := by
  have hpos : 0 < ((t : ℝ) + 1) := by positivity
  constructor
  · apply isEtaBestResponse1_of_pure
    intro a
    have hsum : rowCum u r t a ≤
        ((t : ℝ) + 1) * payoff u (histP r t) (histQ r t) + ε * ((t : ℝ) + 1) := by
      calc rowCum u r t a
          = ∑ b, histQ r t b * rowCum u r t a := by
              rw [← Finset.sum_mul, (histQ r t).sum_one, one_mul]
        _ ≤ ∑ b, histQ r t b * (colCum u r t b + ε * ((t : ℝ) + 1)) := by
              refine Finset.sum_le_sum (fun b _ => ?_)
              exact mul_le_mul_of_nonneg_left (h a b) ((histQ r t).nonneg b)
        _ = (∑ b, histQ r t b * colCum u r t b) +
              (∑ b, histQ r t b * (ε * ((t : ℝ) + 1))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              ring
        _ = (∑ b, histQ r t b * colCum u r t b) +
              (∑ b, histQ r t b) * (ε * ((t : ℝ) + 1)) := by
              rw [← Finset.sum_mul]
        _ = ((t : ℝ) + 1) * payoff u (histP r t) (histQ r t) + ε * ((t : ℝ) + 1) := by
              rw [← payoff_mul_eq_sum_colCum u r t (histQ r t),
                (histQ r t).sum_one, one_mul]
    have hsum' : ((t : ℝ) + 1) * payoff u (Mix.pure a) (histQ r t) ≤
        ((t : ℝ) + 1) * (payoff u (histP r t) (histQ r t) + ε) := by
      have hL : ((t : ℝ) + 1) * payoff u (Mix.pure a) (histQ r t) = rowCum u r t a := rfl
      have hR : ((t : ℝ) + 1) * (payoff u (histP r t) (histQ r t) + ε)
          = ((t : ℝ) + 1) * payoff u (histP r t) (histQ r t) + ε * ((t : ℝ) + 1) := by ring
      rw [hL, hR]
      exact hsum
    exact le_of_mul_le_mul_left hsum' hpos
  · apply isEtaBestResponse2_of_pure
    intro b
    have hsum : ((t : ℝ) + 1) * payoff u (histP r t) (histQ r t) ≤
        colCum u r t b + ε * ((t : ℝ) + 1) := by
      calc ((t : ℝ) + 1) * payoff u (histP r t) (histQ r t)
          = ∑ a, histP r t a * rowCum u r t a := by
              rw [payoff_mul_eq_sum_rowCum]
        _ ≤ ∑ a, histP r t a * (colCum u r t b + ε * ((t : ℝ) + 1)) := by
              refine Finset.sum_le_sum (fun a _ => ?_)
              exact mul_le_mul_of_nonneg_left (h a b) ((histP r t).nonneg a)
        _ = (∑ a, histP r t a * colCum u r t b) +
              (∑ a, histP r t a * (ε * ((t : ℝ) + 1))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              ring
        _ = (∑ a, histP r t a) * colCum u r t b + (∑ a, histP r t a) * (ε * ((t : ℝ) + 1)) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = colCum u r t b + ε * ((t : ℝ) + 1) := by
              rw [(histP r t).sum_one, one_mul, one_mul]
    have hsum' : ((t : ℝ) + 1) * payoff u (histP r t) (histQ r t) ≤
        ((t : ℝ) + 1) * (payoff u (histP r t) (Mix.pure b) + ε) := by
      have hR : ((t : ℝ) + 1) * (payoff u (histP r t) (Mix.pure b) + ε) =
          colCum u r t b + ε * ((t : ℝ) + 1) := by
        rw [mul_add]
        unfold colCum
        ring
      rw [hR]
      exact hsum
    exact le_of_mul_le_mul_left hsum' hpos

lemma isEpsNash_of_dualityGap_le (u : A → B → ℝ) (r : SelfPlayRun u)
    {ε : ℝ} {t : ℕ} (h : dualityGap u r t ≤ ε * ((t : ℝ) + 1)) :
    IsEpsNash u ε (histP r t) (histQ r t) := by
  apply isEpsNash_of_rowCum_sub_colCum u r
  intro a b
  have h1 := rowCum_sub_colCum_le_dualityGap u r t a b
  linarith



def gameSize (A B : Type*) [Fintype A] [Fintype B] : ℕ :=
  Fintype.card A * Fintype.card B

def PolyExpConvergence (u : A → B → ℝ) (r : SelfPlayRun u) : Prop :=
  ∃ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ,
      C * (((gameSize A B + 1 : ℕ) : ℝ) ^ k) * Real.exp (C / ε) ≤ t →
        IsEpsNash u ε (histP r t) (histQ r t)

def ConvergesToEpsNash (u : A → B → ℝ) (r : SelfPlayRun u) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, IsEpsNash u ε (histP r t) (histQ r t)

def DualityGapTendstoZero (u : A → B → ℝ) (r : SelfPlayRun u) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, dualityGap u r t ≤ ε * ((t : ℝ) + 1)

lemma convergesToEpsNash_of_dualityGap (u : A → B → ℝ) (r : SelfPlayRun u)
    (h : DualityGapTendstoZero u r) : ConvergesToEpsNash u r := by
  intro ε hε
  obtain ⟨T, hT⟩ := h ε hε
  exact ⟨T, fun t ht => isEpsNash_of_dualityGap_le u r (hT t ht)⟩

theorem polyExpConvergence_implies_convergence {u : A → B → ℝ} {r : SelfPlayRun u}
    (h : PolyExpConvergence u r) : ConvergesToEpsNash u r := by
  rintro ε hε
  obtain ⟨k, C, _hC, hbound⟩ := h
  refine ⟨Nat.ceil (C * (((gameSize A B + 1 : ℕ) : ℝ) ^ k) * Real.exp (C / ε)), ?_⟩
  intro t ht
  apply hbound ε hε t
  have hle := Nat.le_ceil (C * (((gameSize A B + 1 : ℕ) : ℝ) ^ k) * Real.exp (C / ε))
  have ht' : ((Nat.ceil (C * (((gameSize A B + 1 : ℕ) : ℝ) ^ k) *
      Real.exp (C / ε))) : ℝ) ≤ t := by
    exact_mod_cast ht
  exact hle.trans ht'

def Conjecture5 (u : A → B → ℝ) (r : SelfPlayRun u) : Prop :=
  Condition1 u → CapacityCondition u r → MCTSCondition r →
    HistoricalOpponentCondition u r → ConvergesToEpsNash u r

end SelfPlay

end DeepSelfPlay
