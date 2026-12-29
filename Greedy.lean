import Std

/-!
# Negative differences in Kimberling's greedy sequence

The first vertex is indexed by 0, so `diff a n` is the move from
a(n) to a(n+1), i.e. Kimberling's d(n+2). The initial zero can be
ignored since moves cannot repeat vertices. No external dependencies.
-/

namespace Greedy

def diff (a : Nat → Nat) (n : Nat) : Int := (a (n+1) : Int) - a n

/-- A candidate at time n must be positive, new and reached by a new move. -/
def Legal (a : Nat → Nat) (n y : Nat) : Prop :=
  0 < y ∧ (∀ i, i ≤ n → a i ≠ y) ∧
    ∀ i, i < n → diff a i ≠ (y : Int) - a n

/-- Negative moves precede all positive moves. Within a sign, shorter first. -/
def Earliest (x y z : Nat) : Prop :=
  (y < x ∧ (z > x ∨ z ≤ y)) ∨ (x < y ∧ x < z ∧ y ≤ z)

structure Walk (a : Nat → Nat) : Prop where
  start : a 0 = 1
  legal : ∀ n, Legal a n (a (n+1))
  best : ∀ n y, Legal a n y → Earliest (a n) (a (n+1)) y

variable {a : Nat → Nat}

theorem Walk.positive (w : Walk a) (n : Nat) : 0 < a n := by
  cases n with
  | zero => rw [w.start]; decide
  | succ n => exact (w.legal n).1

theorem Walk.simple (w : Walk a) : Function.Injective a := by
  have sep : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij
    cases j with
    | zero => omega
    | succ j => exact (w.legal j).2.1 i (by omega)
  intro i j h
  have u : ¬i < j := fun h' => sep i j h' h
  have v : ¬j < i := fun h' => sep j i h' h.symm
  omega

theorem Walk.rainbow (w : Walk a) : Function.Injective (diff a) := by
  intro i j h
  have u : ¬i < j := fun h' => (w.legal j).2.2 i h' h
  have v : ¬j < i := fun h' => (w.legal i).2.2 j h' h.symm
  omega

private theorem eventually_avoids {α : Type} (f : Nat → α)
    (hf : Function.Injective f) (x : α) :
    ∃ N, ∀ n, N ≤ n → f n ≠ x := by
  by_cases hx : ∃ j, f j = x
  · obtain ⟨j,hj⟩ := hx
    exact ⟨j+1, fun n hn e => by have := hf (e.trans hj.symm); omega⟩
  · exact ⟨0, fun n _ e => hx ⟨n,e⟩⟩

private theorem eventually_big (f : Nat → Int) (hf : Function.Injective f)
    (b : Nat) : ∃ N, ∀ n, N ≤ n → f n < -(b : Int) ∨ (b : Int) < f n := by
  induction b with
  | zero =>
    obtain ⟨N,h⟩ := eventually_avoids f hf 0
    exact ⟨N, fun n hn => by have := h n hn; omega⟩
  | succ b ih =>
    obtain ⟨N,h⟩ := ih
    obtain ⟨M,u⟩ := eventually_avoids f hf (b+1 : Int)
    obtain ⟨K,v⟩ := eventually_avoids f hf (-(b+1) : Int)
    refine ⟨N+M+K, fun n hn => ?_⟩
    have h₁ := h n (by omega)
    have h₂ := u n (by omega)
    have h₃ := v n (by omega)
    omega

theorem Walk.escape (w : Walk a) (b : Nat) :
    ∃ N, ∀ n, N ≤ n → b < a n := by
  have hi : Function.Injective (fun n => (a n : Int)) :=
    fun i j h => w.simple (by change (a i : Int) = a j at h; omega)
  obtain ⟨N,h⟩ := eventually_big _ hi b
  exact ⟨N, fun n hn => by have : (a n : Int) < -↑b ∨ ↑b < (a n : Int) := h n hn; omega⟩

theorem bounded_prefix (a : Nat → Nat) (N : Nat) :
    ∃ B, ∀ i, i ≤ N → a i ≤ B := by
  induction N with
  | zero => exact ⟨a 0, fun i hi => by rw [show i = 0 by omega]; omega⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B + a (n+1), fun i hi => ?_⟩
    by_cases h : i = n+1
    · subst i; omega
    · have := hB i (by omega); omega


/-- If -p is missing, each sufficiently high visited value must already
have had its predecessor in that residue class. -/
theorem Walk.predecessors (w : Walk a) (p : Nat) (hp : 0 < p)
    (miss : ∀ i, diff a i ≠ -(p : Int)) :
    ∃ B, ∀ i y, B < y → a i = y+p → ∃ j, j < i ∧ a j = y := by
  obtain ⟨N,hN⟩ := eventually_big _ w.rainbow p
  obtain ⟨B,hB⟩ := bounded_prefix a N
  refine ⟨B, fun i y hy he => ?_⟩
  by_cases prev : ∃ j, j < i ∧ a j = y
  · exact prev
  have hi : N ≤ i := by
    by_cases h : i ≤ N
    · have := hB i h; omega
    · omega
  have legal : Legal a i y := by
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj ha
      by_cases eq : j = i
      · subst j; omega
      · exact prev ⟨j, by omega, ha⟩
    · intro j _ ha
      apply miss j
      omega
  have h := w.best i y legal
  have e := hN i hi
  unfold Earliest at h
  unfold diff at e
  omega

/-- Above B, large multiples of p cannot move forward by one step,
since each intermediate value must have occurred in order. -/
theorem Walk.earlier_chain (w : Walk a) {B p : Nat}
    (pred : ∀ i y, B < y → a i = y+p → ∃ j, j < i ∧ a j = y)
    (i : Nat) (hi : B < a i) (k j : Nat) (e : a j = a i + k*p) :
    i+k ≤ j := by
  induction k generalizing j with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero] at e
    have := w.simple e
    omega
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at e
    obtain ⟨m,hm,em⟩ := pred j (a i + k*p) (by omega) e
    have := ih m em
    omega

/-- Unbounded positive moves occur arbitrarily late. -/
theorem Walk.rises (w : Walk a) (N p : Nat) :
    ∃ i, N ≤ i ∧ a i + p < a (i+1) := by
  obtain ⟨K,hK⟩ := eventually_big _ w.rainbow p
  let m := N + K
  by_cases up : ∃ i, N ≤ i ∧ a i + p < a (i+1)
  · exact up
  have desc : ∀ k, a (m+k) + k ≤ a m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hK (m+k) (by unfold m; omega)
      unfold diff at h
      have no : ¬a (m+k) + p < a (m+k+1) :=
        fun h' => up ⟨m+k, by unfold m; omega, h'⟩
      rw [← Nat.add_assoc m k 1]
      omega
  have := desc (a m + 1)
  omega

/-- The negative half of Kimberling's Problem 13(2). -/
theorem Walk.all_negative (w : Walk a) (p : Nat) (hp : 0 < p) :
    ∃ i, diff a i = -(p : Int) := by
  by_cases done : ∃ i, diff a i = -(p : Int)
  · exact done
  obtain ⟨B,pred⟩ := w.predecessors p hp (fun i h => done ⟨i,h⟩)
  obtain ⟨N,hN⟩ := w.escape B
  obtain ⟨H,hH⟩ := bounded_prefix a N
  let k := H + 2
  have kg : 2 ≤ k := by unfold k; omega
  have kp := Nat.le_mul_of_pos_right k hp
  have unused : ∀ j, diff a j ≠ (↑(k*p) : Int) := by
    intro j he
    unfold diff at he
    by_cases hj : j < N
    · have := hH (j+1) hj
      unfold k at *
      omega
    · have := w.earlier_chain pred j (hN j (by omega)) k (j+1) (by omega)
      omega
  obtain ⟨i,hi,rise⟩ := w.rises N (k*p)
  have legal : Legal a i (a i + k*p) := by
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj e
      have := w.earlier_chain pred i (hN i hi) k j e
      omega
    · intro j _ e
      apply unused j
      omega
  have h := w.best i _ legal
  unfold Earliest at h
  omega

end Greedy

namespace Greedy

private def cost (x y : Nat) : Nat := if y < x then x-y else x+y

private theorem minimize (P : Nat → Prop) (f : Nat → Nat) (ex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → f n ≤ f m := by
  suffices aux : ∀ b n, P n → f n = b →
      ∃ i, P i ∧ ∀ m, P m → f i ≤ f m by
    obtain ⟨n,hn⟩ := ex
    exact aux (f n) n hn rfl
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro n hn he
    by_cases h : ∃ m, P m ∧ f m < b
    · obtain ⟨m,hm,lt⟩ := h
      exact ih (f m) lt m hm rfl
    · exact ⟨n,hn,fun m hm => Nat.le_of_not_lt (fun lt => h ⟨m,hm,by omega⟩)⟩

private def Next (a : Nat → Nat) (n y : Nat) : Prop :=
  Legal a n y ∧ ∀ z, Legal a n z → Earliest (a n) y z

private theorem exists_next (a : Nat → Nat) (n : Nat) : ∃ y, Next a n y := by
  have ex : ∃ y, Legal a n y := by
    obtain ⟨B,hB⟩ := bounded_prefix a n
    refine ⟨a n+B+1, by omega, fun i hi => ?_, fun i hi => ?_⟩
    · have := hB i hi; omega
    · have := hB (i+1) hi
      unfold diff
      omega
  obtain ⟨y,hy,mincost⟩ := minimize _ (cost (a n)) ex
  refine ⟨y,hy,fun z hz => ?_⟩
  have ny := hy.2.1 n (Nat.le_refl n)
  have nz := hz.2.1 n (Nat.le_refl n)
  have e := mincost z hz
  unfold Earliest
  unfold cost at e
  split at e <;> split at e <;> omega

private theorem legal_of_agree {a b : Nat → Nat} {n : Nat}
    (agree : ∀ i, i ≤ n → a i = b i) {y : Nat} (t : Legal a n y) :
    Legal b n y := by
  refine ⟨t.1,fun i hi => ?_,fun i hi => ?_⟩
  · rw [← agree i hi]
    exact t.2.1 i hi
  · have h := t.2.2 i hi
    unfold diff at h ⊢
    rw [← agree i (by omega), ← agree (i+1) hi, ← agree n (by omega)]
    exact h

private noncomputable def segment : Nat → Nat → Nat
  | 0 => fun _ => 1
  | n+1 =>
    let a := segment n
    fun i => if i ≤ n then a i else Classical.choose (exists_next a n)

/-- The sequence itself, constructed by taking the diagonal of its prefixes. -/
noncomputable def sequence (n : Nat) : Nat := segment n n

private theorem agree_segment (n i : Nat) (hi : i ≤ n) :
    sequence i = segment n i := by
  induction n with
  | zero =>
    rw [show i = 0 by omega]
    rfl
  | succ n ih =>
    by_cases e : i = n+1
    · subst i; rfl
    · have le : i ≤ n := by omega
      rw [ih le, segment]
      exact (ite_eq_left le).symm

private theorem sequence_next (n : Nat) :
    Next sequence n (sequence (n+1)) := by
  let a := segment n
  let y := Classical.choose (exists_next a n)
  have t : Next a n y := Classical.choose_spec (exists_next a n)
  have e : sequence (n+1) = y := by
    unfold sequence
    rw [segment]
    exact ite_eq_right (by omega)
  rw [e]
  have h : ∀ i, i ≤ n → sequence i = a i := agree_segment n
  refine ⟨legal_of_agree (fun i hi => (h i hi).symm) t.1,fun z hz => ?_⟩
  rw [h n (by omega)]
  exact t.2 z (legal_of_agree h hz)

theorem sequence_walk : Walk sequence :=
  ⟨rfl,fun n => (sequence_next n).1,fun n => (sequence_next n).2⟩

theorem unique {a b : Nat → Nat} (w : Walk a) (v : Walk b) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [w.start, v.start]
    | succ n =>
      have h : ∀ i, i ≤ n → a i = b i := fun i hi => ih i (by omega)
      have r := w.best n _ (legal_of_agree (fun i hi => (h i hi).symm) (v.legal n))
      have s := v.best n _ (legal_of_agree h (w.legal n))
      rw [h n (by omega)] at r
      unfold Earliest at r s
      omega

theorem negative_exactly_once (p : Nat) (hp : 0 < p) :
    ∃ i, diff sequence i = -(p : Int) ∧
      ∀ j, diff sequence j = -(p : Int) → j = i := by
  obtain ⟨i,h⟩ := sequence_walk.all_negative p hp
  exact ⟨i,h, fun j e => sequence_walk.rainbow (e.trans h.symm)⟩

end Greedy
