module

public import BetterInformed.Test

/-!
# The schedule of the maker

After period `t₀` the time is cut into parts. In the part from `G j` to `G (j + 1)` the maker first
waits until `a j`, and then runs a block of kind `κ₀ + j`. While it waits, it takes arm `1` in few
periods, so that no other run is long enough to announce such a block.
-/

@[expose] public section

noncomputable section

open Filter

namespace BetterInformed

/-- The length of a run and a block of kind `κ` together. -/
def blockLen (n κ : ℕ) : ℕ := runLen n κ + examDelay n κ + 2

/-- The schedule: examinations are in `good` periods, and blocks take up few periods. -/
structure Schedule (n κ₀ t₀ : ℕ) (good : ℕ → Prop) (G a : ℕ → ℕ) : Prop where
  zero : G 0 = t₀
  succ : ∀ j, G (j + 1) = a j + blockLen n (κ₀ + j)
  lt : ∀ j, G j < a j
  sparse : ∀ j, (j + 1) * (G j + blockLen n (κ₀ + j) + 2) ≤ a j
  good_exam : ∀ j, good (a j + runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j))

lemma exists_schedule (n κ₀ t₀ : ℕ) {good : ℕ → Prop} (h : ∃ᶠ t in atTop, good t) :
    ∃ G a, Schedule n κ₀ t₀ good G a := by
  have key (j g : ℕ) : ∃ a, g < a ∧ (j + 1) * (g + blockLen n (κ₀ + j) + 2) ≤ a ∧
      good (a + runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j)) := by
    obtain ⟨t, ht, hg⟩ := frequently_atTop.1 h
      ((j + 1) * (g + blockLen n (κ₀ + j) + 2) + g + blockLen n (κ₀ + j) + 1)
    unfold blockLen at ht ⊢
    refine ⟨t - (runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j)), by omega, by omega, ?_⟩
    rwa [show t - (runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j)) + runLen n (κ₀ + j) + 1 +
      examDelay n (κ₀ + j) = t by omega]
  choose f h1 h2 h3 using key
  let G : ℕ → ℕ := fun j ↦ Nat.rec t₀ (fun j g ↦ f j g + blockLen n (κ₀ + j)) j
  exact ⟨G, fun j ↦ f j (G j), rfl, fun j ↦ rfl, fun j ↦ h1 _ _, fun j ↦ h2 _ _, fun j ↦ h3 _ _⟩

/-- While the maker waits in part `j`, it takes arm `1` in the periods with this property. -/
def Marked (G a : ℕ → ℕ) (j t : ℕ) : Prop := (t - G j) % (j + 1) = 0 ∨ t + 1 = a j

/-- The periods in which the maker takes the arm that looks best. -/
def Free (G a : ℕ → ℕ) (t : ℕ) : Prop := ∃ j, G j ≤ t ∧ t < a j ∧ ¬Marked G a j t

variable {n κ₀ t₀ : ℕ} {good : ℕ → Prop} {G a : ℕ → ℕ}

namespace Schedule

lemma lt_succ (h : Schedule n κ₀ t₀ good G a) (j : ℕ) : a j < G (j + 1) := by
  rw [h.succ]; unfold blockLen; omega

lemma strictMono (h : Schedule n κ₀ t₀ good G a) : StrictMono G :=
  strictMono_nat_of_lt_succ fun j ↦ (h.lt j).trans (h.lt_succ j)

lemma exists_part (h : Schedule n κ₀ t₀ good G a) {t : ℕ} (ht : t₀ ≤ t) :
    ∃ j, G j ≤ t ∧ t < G (j + 1) := by
  classical
  have h1 : ∃ j, t < G (j + 1) := ⟨t, by have := h.strictMono.le_apply (x := t + 1); omega⟩
  refine ⟨Nat.find h1, ?_, Nat.find_spec h1⟩
  rcases Nat.eq_zero_or_pos (Nat.find h1) with h2 | h2
  · rw [h2, h.zero]; exact ht
  · have h3 := Nat.find_min h1 (Nat.sub_lt h2 one_pos)
    rw [show Nat.find h1 - 1 + 1 = Nat.find h1 by omega] at h3
    exact not_lt.1 h3

lemma part_unique (h : Schedule n κ₀ t₀ good G a) {t i j : ℕ} (hi : G i ≤ t) (hi' : t < G (i + 1))
    (hj : G j ≤ t) (hj' : t < G (j + 1)) : i = j := by
  have h1 := h.strictMono.lt_iff_lt.1 (hi.trans_lt hj')
  have h2 := h.strictMono.lt_iff_lt.1 (hj.trans_lt hi')
  omega

/-- If the maker follows the schedule, its blocks are blocks of the test. -/
lemma isBlock [NeZero n] (h : Schedule n κ₀ t₀ good G a) (h₀ : t₀ < runLen n κ₀)
    {o : ℕ → Outcome n}
    (h1 : ∀ j t, G j ≤ t → t < a j → Marked G a j t → (o t).1 ≠ 0)
    (h2 : ∀ j t, a j ≤ t → t < a j + runLen n (κ₀ + j) → (o t).1 = 0)
    (h3 : ∀ j, (o (a j + runLen n (κ₀ + j))).1 ≠ 0) (j : ℕ) :
    IsBlock (κ₀ + j) (a j + runLen n (κ₀ + j) + 1) o := by
  refine ⟨a j, rfl, fun i hi ↦ h2 j _ (by omega) (by omega), h3 j, fun b hb ↦ ?_⟩
  have hG (j : ℕ) : (o (G j)).1 ≠ 0 := h1 j _ le_rfl (h.lt j) (.inl (by simp))
  have hmono (i : ℕ) (hi : i ≤ j) : runLen n (κ₀ + i) ≤ runLen n (κ₀ + j) :=
    runLen_strictMono.monotone (by omega)
  rcases Nat.lt_or_ge b t₀ with hbt | hbt
  · refine ⟨t₀ - b, ?_, ?_⟩
    · have := hmono 0 (Nat.zero_le _)
      rw [add_zero] at this
      omega
    · rw [Nat.add_sub_cancel' hbt.le, ← h.zero]; exact hG 0
  obtain ⟨i, hi1, hi2⟩ := h.exists_part hbt
  have hij : i ≤ j := by
    have := h.strictMono.lt_iff_lt.1 (hi1.trans_lt (hb.trans (h.lt_succ j)))
    omega
  have hr := hmono i hij
  have hκ := lt_runLen (n := n) (κ₀ + i)
  rcases Nat.lt_or_ge b (a i) with hba | hba
  · rcases Nat.lt_or_ge (b + i + 1) (a i) with h4 | h4
    · have h5 : (b - G i) * i % (i + 1) < i + 1 := Nat.mod_lt _ (by omega)
      refine ⟨(b - G i) * i % (i + 1), by omega, h1 i _ (by omega) (by omega) (.inl ?_)⟩
      · rw [show b + (b - G i) * i % (i + 1) - G i = (b - G i) + (b - G i) * i % (i + 1) by omega,
          Nat.add_mod_mod, show (b - G i) + (b - G i) * i = (b - G i) * (i + 1) by ring]
        exact Nat.mul_mod_left _ _
    · exact ⟨a i - 1 - b, by omega, h1 i _ (by omega) (by omega) (.inr (by omega))⟩
  · have hij' : i < j := by
      refine Nat.lt_of_le_of_ne hij fun h5 ↦ ?_
      subst h5; omega
    have hr' : runLen n (κ₀ + i) < runLen n (κ₀ + j) := runLen_strictMono (by omega)
    rcases Nat.lt_or_ge (a i + runLen n (κ₀ + i)) b with h4 | h4
    · refine ⟨G (i + 1) - b, ?_, ?_⟩
      · have := h.succ i
        have := examDelay_lt_runLen (n := n) (κ₀ + i)
        unfold blockLen at *
        omega
      · rw [Nat.add_sub_cancel' hi2.le]; exact hG _
    · exact ⟨a i + runLen n (κ₀ + i) - b, by omega, by
        rw [Nat.add_sub_cancel' h4]; exact h3 i⟩

/-! ## Most periods are free -/

/-- The number of periods before `t` that are not free. -/
def busy (G a : ℕ → ℕ) (t : ℕ) : ℕ :=
  open Classical in ((Finset.range t).filter fun s ↦ ¬Free G a s).card

lemma busy_succ (t : ℕ) [Decidable (Free G a t)] :
    busy G a (t + 1) = busy G a t + if Free G a t then 0 else 1 := by
  classical
  unfold busy
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : Free G a t
  · simp [h]
  · rw [ite_eq_left h, ite_eq_right h, Finset.card_insert_of_notMem (by simp)]

lemma busy_add_le (t m : ℕ) : busy G a (t + m) ≤ busy G a t + m := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, busy_succ]
    split_ifs <;> omega

lemma busy_wait_le (j m : ℕ) (hm : G j + m ≤ a j) :
    busy G a (G j + m) ≤ busy G a (G j) + (m + j) / (j + 1) + if G j + m = a j then 1 else 0 := by
  classical
  induction m with
  | zero => rw [add_zero]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  | succ m ih =>
    have ih := ih (by omega)
    rw [ite_eq_right (show ¬G j + m = a j by omega)] at ih
    rw [← add_assoc, busy_succ, show m + 1 + j = m + j + 1 by omega, Nat.succ_div]
    by_cases hf : Free G a (G j + m)
    · rw [ite_eq_left hf]
      split_ifs <;> omega
    · rw [ite_eq_right hf]
      have hM : Marked G a j (G j + m) := by
        by_contra hM
        exact hf ⟨j, by omega, by omega, hM⟩
      rcases hM with hM | hM
      · rw [Nat.add_sub_cancel_left] at hM
        have h1 : j + 1 ∣ m + j + 1 := by
          rw [add_assoc]; exact (Nat.dvd_of_mod_eq_zero hM).add (dvd_refl _)
        rw [ite_eq_left h1]
        split_ifs <;> omega
      · rw [ite_eq_left hM]
        split_ifs <;> omega

lemma busy_le (h : Schedule n κ₀ t₀ good G a) (j t : ℕ) (h1 : G (j + 1) ≤ t)
    (h2 : t < G (j + 1 + 1)) : (j + 1) * busy G a t ≤ 5 * t := by
  have h3 := h.sparse j
  have h4 : (j + 1) * busy G a (G (j + 1)) ≤ 2 * a j := by
    have h5 := busy_wait_le (G := G) (a := a) j (a j - G j) (by have := h.lt j; omega)
    rw [Nat.add_sub_cancel' (h.lt j).le, ite_eq_left rfl] at h5
    have h6 := busy_add_le (G := G) (a := a) (a j) (blockLen n (κ₀ + j))
    rw [← h.succ] at h6
    have h7 : busy G a (G j) ≤ G j := by
      have := busy_add_le (G := G) (a := a) 0 (G j)
      simpa [busy] using this
    have h8 := Nat.mul_div_le (a j - G j + j) (j + 1)
    calc (j + 1) * busy G a (G (j + 1)) ≤ (j + 1) * (G j + (a j - G j + j) / (j + 1) + 1 +
          blockLen n (κ₀ + j)) := Nat.mul_le_mul_left _ (by omega)
      _ = (j + 1) * (G j + blockLen n (κ₀ + j) + 2) + (j + 1) * ((a j - G j + j) / (j + 1)) -
          (j + 1) := by
          refine Nat.eq_sub_of_add_eq ?_
          ring
      _ ≤ 2 * a j := by omega
  have h5 := h.lt_succ j
  have h6 : 2 * (j + 1) ≤ a j := by nlinarith
  have wait (m : ℕ) (hm : G (j + 1) + m ≤ a (j + 1)) :
      (j + 1) * busy G a (G (j + 1) + m) ≤ 2 * a j + m + 2 * (j + 1) := by
    have h7 := busy_wait_le (G := G) (a := a) (j + 1) m hm
    have h8 := Nat.mul_div_le (m + (j + 1)) (j + 1 + 1)
    have h9 : busy G a (G (j + 1) + m) ≤
        busy G a (G (j + 1)) + (m + (j + 1)) / (j + 1 + 1) + 1 :=
      h7.trans (by split_ifs <;> omega)
    have h10 : (j + 1) * ((m + (j + 1)) / (j + 1 + 1)) ≤
        (j + 1 + 1) * ((m + (j + 1)) / (j + 1 + 1)) := Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ (j + 1) * (busy G a (G (j + 1)) + (m + (j + 1)) / (j + 1 + 1) + 1) :=
          Nat.mul_le_mul_left _ h9
      _ = (j + 1) * busy G a (G (j + 1)) + (j + 1) * ((m + (j + 1)) / (j + 1 + 1)) + (j + 1) := by
          ring
      _ ≤ _ := by omega
  rcases Nat.lt_or_ge (a (j + 1)) t with h7 | h7
  · have h8 := h.lt (j + 1)
    have h9 := wait (a (j + 1) - G (j + 1)) (by omega)
    rw [Nat.add_sub_cancel' h8.le] at h9
    have h10 := busy_add_le (G := G) (a := a) (a (j + 1)) (t - a (j + 1))
    rw [Nat.add_sub_cancel' h7.le] at h10
    have h11 := h.sparse (j + 1)
    have h12 := h.succ (j + 1)
    have h13 : (j + 1) * (t - a (j + 1)) ≤ a (j + 1) :=
      (Nat.mul_le_mul (by omega) (by omega)).trans h11
    calc _ ≤ (j + 1) * (busy G a (a (j + 1)) + (t - a (j + 1))) := Nat.mul_le_mul_left _ h10
      _ = (j + 1) * busy G a (a (j + 1)) + (j + 1) * (t - a (j + 1)) := by ring
      _ ≤ _ := by omega
  · have h9 := wait (t - G (j + 1)) (by omega)
    rw [Nat.add_sub_cancel' h1] at h9
    omega

lemma eventually_busy_le (h : Schedule n κ₀ t₀ good G a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, (busy G a t : ℝ) ≤ δ * t := by
  obtain ⟨J, hJ⟩ := exists_nat_ge (5 / δ)
  filter_upwards [eventually_ge_atTop (G (J + 1))] with t ht
  have h0 : t₀ ≤ G (J + 1) := by
    have := h.strictMono.monotone (Nat.zero_le (J + 1))
    rwa [h.zero] at this
  obtain ⟨j, h1, h2⟩ := h.exists_part (h0.trans ht)
  have h3 : J + 1 < j + 1 := h.strictMono.lt_iff_lt.1 (ht.trans_lt h2)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h4 : ((i + 1 : ℕ) : ℝ) * busy G a t ≤ 5 * t := by exact_mod_cast h.busy_le i t h1 h2
  rw [div_le_iff₀ hδ] at hJ
  have h5 : (J : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast (by omega : J ≤ i + 1)
  have h6 : 5 * (busy G a t : ℝ) ≤ 5 * (δ * t) := by
    calc 5 * (busy G a t : ℝ) ≤ (J * δ) * busy G a t := by gcongr
      _ ≤ ((i + 1 : ℕ) * δ) * busy G a t := by gcongr
      _ = δ * (((i + 1 : ℕ) : ℝ) * busy G a t) := by ring
      _ ≤ δ * (5 * t) := by gcongr
      _ = _ := by ring
  linarith

end Schedule

end BetterInformed
