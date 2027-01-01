module

public import BetterInformed.Defs
public import BetterInformed.Resample

/-!
# How the play depends on the draws

The outcome of period `t` is a measurable function of the draws up to `t`. We also define
deterministic strategies that follow a rule from a period `t₀` on.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {SD SA S : Type*} [MeasurableSpace SD] [MeasurableSpace SA] [MeasurableSpace S]

/-- The law of the draw of one period. -/
abbrev drawLaw (μ : Environment n SD SA) : Measure (Draw n SD SA) :=
  (μ : Measure (State n SD SA)).prod (volume.prod volume)

instance (env : ℕ → Environment n SD SA) : IsProbabilityMeasure (gameLaw env) := by
  unfold gameLaw; infer_instance

lemma play_congr (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA) (t : ℕ)
    {ω ω' : ℕ → Draw n SD SA} (h : ∀ s ≤ t, ω s = ω' s) :
    play order maker adviser ω t = play order maker adviser ω' t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h1 : (fun s : Fin t ↦ play order maker adviser ω s) =
        fun s : Fin t ↦ play order maker adviser ω' s :=
      funext fun s ↦ ih s s.2 fun r hr ↦ h r (by omega)
    have h2 (s : Fin (t + 1)) : ω s = ω' s := h s (by omega)
    rw [play.eq_def order maker adviser ω t, play.eq_def order maker adviser ω' t]
    simp only [h1, h2, h t le_rfl]

lemma play_update (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA) {t s : ℕ}
    (hts : t < s) (ω : ℕ → Draw n SD SA) (x : Draw n SD SA) :
    play order maker adviser (Function.update ω s x) t = play order maker adviser ω t :=
  play_congr _ _ _ _ fun r hr ↦ Function.update_of_ne (by omega) _ _

lemma play_payoff (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA) (t : ℕ)
    (ω : ℕ → Draw n SD SA) : (play order maker adviser ω t).2.2 =
      (ω t).1.1 (play order maker adviser ω t).1 := by
  rw [play.eq_def]

lemma measurable_eval_arm {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Fin n → ℝ} {d : Ω → Fin n}
    (hf : Measurable f) (hd : Measurable d) : Measurable fun ω ↦ f ω (d ω) :=
  (measurable_from_prod_countable_left (f := fun p : (Fin n → ℝ) × Fin n ↦ p.1 p.2)
    fun i ↦ measurable_pi_apply i).comp (hf.prodMk hd)

lemma measurable_respond {Ω : Type*} [MeasurableSpace Ω] {t : ℕ} (σ : Strategy n S)
    {seen : Ω → Fin n} {info : Ω → (Fin t → Outcome n) × (Fin (t + 1) → S × unitInterval)}
    (hs : Measurable seen) (hi : Measurable info) :
    Measurable fun ω ↦ (σ t (some (seen ω))).val (info ω) :=
  (measurable_from_prod_countable_right (f := fun p : Fin n ×
    ((Fin t → Outcome n) × (Fin (t + 1) → S × unitInterval)) ↦ (σ t (some p.1)).val p.2)
    fun s ↦ (σ t (some s)).2).comp (hs.prodMk hi)

lemma measurable_play (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA)
    (t : ℕ) : Measurable fun ω ↦ play order maker adviser ω t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hpast : Measurable fun ω ↦ fun s : Fin t ↦ play order maker adviser ω s :=
      measurable_pi_iff.2 fun s ↦ ih s s.2
    have hD : Measurable fun ω : ℕ → Draw n SD SA ↦ fun s : Fin (t + 1) ↦
        (makerSignal (ω s).1, (ω s).2.1) := by
      unfold makerSignal; fun_prop
    have hA : Measurable fun ω : ℕ → Draw n SD SA ↦ fun s : Fin (t + 1) ↦
        (adviserSignal (ω s).1, (ω s).2.2) := by
      unfold adviserSignal; fun_prop
    have hx : Measurable fun ω : ℕ → Draw n SD SA ↦ (ω t).1.1 := by fun_prop
    have hD0 := (maker t none).2.comp (hpast.prodMk hD)
    have hA0 := (adviser t none).2.comp (hpast.prodMk hA)
    have hD1 := measurable_respond maker hA0 (hpast.prodMk hD)
    have hA1 := measurable_respond adviser hD0 (hpast.prodMk hA)
    cases order
    · simp only [play.eq_def _ _ _ _ t]
      exact hD0.prodMk (hA0.prodMk (measurable_eval_arm hx hD0))
    · simp only [play.eq_def _ _ _ _ t]
      exact hD0.prodMk (hA1.prodMk (measurable_eval_arm hx hD0))
    · simp only [play.eq_def _ _ _ _ t]
      exact hD1.prodMk (hA0.prodMk (measurable_eval_arm hx hD1))

lemma measurable_plays (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA) :
    Measurable (play order maker adviser) :=
  measurable_pi_iff.2 fun t ↦ measurable_play order maker adviser t

/-- For a fixed past, the action of the adviser depends on its signal, its coin, and the action of
the maker if it is seen. -/
lemma exists_adviser_response (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA)
    (t : ℕ) (ω : ℕ → Draw n SD SA) {d : Fin n}
    (hd : ∀ x, (play order maker adviser (Function.update ω t x) t).1 = d) :
    ∃ f : SA × unitInterval → Fin n, Measurable f ∧
      ∀ x, (play order maker adviser (Function.update ω t x) t).2.1 = f (x.1.2.2, x.2.2) := by
  let info (z : SA × unitInterval) : (Fin t → Outcome n) × (Fin (t + 1) → SA × unitInterval) :=
    (fun s ↦ play order maker adviser ω s,
      fun s ↦ if s.val = t then z else (adviserSignal (ω s).1, (ω s).2.2))
  have hinfo : Measurable info := by
    refine measurable_const.prodMk (measurable_pi_iff.2 fun s ↦ ?_)
    by_cases h : s.val = t <;> simp only [h, ite_true, ite_false] <;> fun_prop
  have h1 (x : Draw n SD SA) : (fun s : Fin t ↦ play order maker adviser (Function.update ω t x) s)
      = fun s : Fin t ↦ play order maker adviser ω s :=
    funext fun s ↦ play_update _ _ _ s.2 _ _
  have h2 (x : Draw n SD SA) : (fun s : Fin (t + 1) ↦ (adviserSignal (Function.update ω t x s).1,
      (Function.update ω t x s).2.2)) = (info (x.1.2.2, x.2.2)).2 := by
    funext s
    by_cases h : s.val = t
    · simp [info, h, adviserSignal]
    · simp [info, h]
  cases order
  · refine ⟨fun z ↦ (adviser t none).val (info z), (adviser t none).2.comp hinfo, fun x ↦ ?_⟩
    rw [play]; simp only [h1, h2]; rfl
  · refine ⟨fun z ↦ (adviser t (some d)).val (info z), (adviser t _).2.comp hinfo, fun x ↦ ?_⟩
    rw [← hd x, play]; simp only [h1, h2]; rfl
  · refine ⟨fun z ↦ (adviser t none).val (info z), (adviser t none).2.comp hinfo, fun x ↦ ?_⟩
    rw [play]; simp only [h1, h2]; rfl

/-- For a fixed past, the action of the maker depends on its signal, its coin, and the action of
the adviser if it is seen. -/
lemma exists_maker_response (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA)
    (t : ℕ) (ω : ℕ → Draw n SD SA) {a : Fin n}
    (ha : ∀ x, (play order maker adviser (Function.update ω t x) t).2.1 = a) :
    ∃ f : SD × unitInterval → Fin n, Measurable f ∧
      ∀ x, (play order maker adviser (Function.update ω t x) t).1 = f (x.1.2.1, x.2.1) := by
  let info (z : SD × unitInterval) : (Fin t → Outcome n) × (Fin (t + 1) → SD × unitInterval) :=
    (fun s ↦ play order maker adviser ω s,
      fun s ↦ if s.val = t then z else (makerSignal (ω s).1, (ω s).2.1))
  have hinfo : Measurable info := by
    refine measurable_const.prodMk (measurable_pi_iff.2 fun s ↦ ?_)
    by_cases h : s.val = t <;> simp only [h, ite_true, ite_false] <;> fun_prop
  have h1 (x : Draw n SD SA) : (fun s : Fin t ↦ play order maker adviser (Function.update ω t x) s)
      = fun s : Fin t ↦ play order maker adviser ω s :=
    funext fun s ↦ play_update _ _ _ s.2 _ _
  have h2 (x : Draw n SD SA) : (fun s : Fin (t + 1) ↦ (makerSignal (Function.update ω t x s).1,
      (Function.update ω t x s).2.1)) = (info (x.1.2.1, x.2.1)).2 := by
    funext s
    by_cases h : s.val = t
    · simp [info, h, makerSignal]
    · simp [info, h]
  cases order
  · refine ⟨fun z ↦ (maker t none).val (info z), (maker t none).2.comp hinfo, fun x ↦ ?_⟩
    rw [play]; simp only [h1, h2]; rfl
  · refine ⟨fun z ↦ (maker t none).val (info z), (maker t none).2.comp hinfo, fun x ↦ ?_⟩
    rw [play]; simp only [h1, h2]; rfl
  · refine ⟨fun z ↦ (maker t (some a)).val (info z), (maker t _).2.comp hinfo, fun x ↦ ?_⟩
    rw [← ha x, play]; simp only [h1, h2]; rfl

/-! ## Rules -/

/-- The strategy that always chooses the same arm. -/
def constant (S : Type*) [MeasurableSpace S] (i : Fin n) : Strategy n S :=
  fun _ _ ↦ ⟨fun _ ↦ i, measurable_const⟩


/-- A deterministic rule for the action in period `t`. It uses the outcomes and the signal of the
present period. -/
abbrev Rule (n : ℕ) (S : Type*) [MeasurableSpace S] :=
  (t : ℕ) → {f : (ℕ → Outcome n) × S → Fin n // Measurable f}

variable [NeZero n]

/-- The outcomes before `t`, followed by a constant. -/
def cut (t : ℕ) (o : ℕ → Outcome n) : ℕ → Outcome n :=
  fun s ↦ if s < t then o s else (0, 0, 0)

lemma cut_of_lt {s t : ℕ} (h : s < t) (o : ℕ → Outcome n) : cut t o s = o s := by simp [cut, h]

/-- The strategy that plays like `σ` before `t₀` and then follows the rule. -/
def follow (t₀ : ℕ) (σ : Strategy n S) (R : Rule n S) : Strategy n S := fun t seen ↦
  if t < t₀ then σ t seen else
    ⟨fun p ↦ (R t).val (fun s ↦ if h : s < t then p.1 ⟨s, h⟩ else (0, 0, 0),
      (p.2 (Fin.last t)).1), by
      refine (R t).2.comp (Measurable.prodMk (measurable_pi_iff.2 fun s ↦ ?_) (by fun_prop))
      by_cases h : s < t <;> simp only [h, dite_true, dite_false] <;> fun_prop⟩

lemma play_follow_maker {t₀ t : ℕ} (ht : t₀ ≤ t) (order : MoveOrder) (σ : Strategy n SD)
    (R : Rule n SD) (adviser : Strategy n SA) (ω : ℕ → Draw n SD SA) :
    (play order (follow t₀ σ R) adviser ω t).1 =
      (R t).val (cut t (play order (follow t₀ σ R) adviser ω), (ω t).1.2.1) := by
  rw [play.eq_def]
  cases order <;> simp only [follow, not_lt.2 ht, ite_false] <;> rfl

lemma play_follow_adviser {t₀ t : ℕ} (ht : t₀ ≤ t) (order : MoveOrder) (σ : Strategy n SA)
    (R : Rule n SA) (maker : Strategy n SD) (ω : ℕ → Draw n SD SA) :
    (play order maker (follow t₀ σ R) ω t).2.1 =
      (R t).val (cut t (play order maker (follow t₀ σ R) ω), (ω t).1.2.2) := by
  rw [play.eq_def]
  cases order <;> simp only [follow, not_lt.2 ht, ite_false] <;> rfl

end BetterInformed
