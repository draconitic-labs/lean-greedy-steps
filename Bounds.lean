import Greedy

/-! A finite waiting-time bound, independent of the infinitary argument. -/
namespace Greedy

private theorem capacity {α : Type} [BEq α] [LawfulBEq α]
    (f : Nat → α) (n : Nat) (l : List α)
    (sep : ∀ i j, i < n → j < n → f i = f j → i = j)
    (cover : ∀ i, i < n → f i ∈ l) : n ≤ l.length := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have hn := cover n (by omega)
    have hpos : 0 < l.length := by cases l <;> simp_all
    have le : n ≤ (l.erase (f n)).length := by
      apply ih _ (fun i j hi hj => sep i j (by omega) (by omega))
      intro i hi
      have ne : f i ≠ f n := fun e => by have := sep i n (by omega) (by omega) e; omega
      exact (List.mem_erase_of_ne ne).mpr (cover i (by omega))
    rw [List.length_erase_of_mem hn] at le
    omega

variable {a : Nat → Nat}

/-- With n moves completed, there are n+1 occupied values and n used
steps. A rise cannot skip any lower positive value for another reason. -/
theorem Walk.height (w : Walk a) (n : Nat) : a n ≤ 2*n+1 := by
  induction n with
  | zero => rw [w.start]; decide
  | succ n ih =>
    by_cases h : a (n+1) ≤ a n
    · omega
    let used := ((List.range (n+1)).map a) ++
      ((List.range n).map (fun i => ((a n : Int) + diff a i).toNat))
    have cover : ∀ i, i < a (n+1) - 1 → i+1 ∈ used := by
      intro i hi
      by_cases old : ∃ j, j ≤ n ∧ a j = i+1
      · obtain ⟨j,hj,e⟩ := old
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
          ⟨j,List.mem_range.mpr (by omega),e⟩))
      by_cases step : ∃ j, j < n ∧ diff a j = ((i+1 : Nat) : Int) - a n
      · obtain ⟨j,hj,e⟩ := step
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨j,List.mem_range.mpr hj,by change ((a n : Int) + diff a j).toNat = i+1; omega⟩))
      have legal : Legal a n (i+1) := ⟨by omega,fun j hj e => old ⟨j,hj,e⟩,
        fun j hj e => step ⟨j,hj,e⟩⟩
      have hb := w.best n _ legal
      unfold Earliest at hb
      omega
    have le := capacity (fun i => i+1) _ _ (fun i j _ _ e => Nat.succ.inj e) cover
    simp [used] at le
    omega

/-- When -p is still missing, but all smaller negative moves have
appeared by time T, visits above height 2T+1 must respect their order
in each residue class modulo p. -/
private theorem order {p T N : Nat}
    (w : Walk a) (hp : 0 < p) (past : ∀ u, 0 < u → u < p →
      ∃ j, j < T ∧ diff a j = -(u : Int))
    (miss : ∀ i, i ≤ N → diff a i ≠ -(p : Int))
    (i : Nat) (hi : 2*T+1 < a i) (k j : Nat) (hj : j ≤ N)
    (e : a j = a i + k*p) : i+k ≤ j := by
  induction k generalizing j with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero] at e
    have := w.simple e
    omega
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at e
    by_cases old : ∃ t, t < j ∧ a t = a i + k*p
    · obtain ⟨t,ht,et⟩ := old
      have := ih t (by omega) et
      omega
    have late : T ≤ j := by have := w.height j; omega
    have legal : Legal a j (a i + k*p) := by
      refine ⟨by omega,?_,?_⟩
      · intro t ht eq
        by_cases h : t = j
        · subst t; omega
        · exact old ⟨t,by omega,eq⟩
      · intro t ht eq
        apply miss t (by omega)
        omega
    have r := w.best j _ legal
    have no := miss j hj
    unfold Earliest at r
    unfold diff at no
    obtain ⟨t,ht,et⟩ := past (a j - a (j+1)) (by omega) (by omega)
    have s := (w.legal j).2.2 t (by omega)
    omega


/-- At most H previously used multiples 2p,3p,... can start below
or at H. Each of the first H+1 has a new endpoint from any higher x. -/
private theorem short_rise {p T N : Nat}
    (w : Walk a) (hp : 0 < p) (past : ∀ u, 0 < u → u < p →
      ∃ j, j < T ∧ diff a j = -(u : Int))
    (miss : ∀ i, i ≤ N → diff a i ≠ -(p : Int))
    (i : Nat) (hi : i < N) (rise : a i < a (i+1)) :
    a i ≤ 2*T+1 ∨ a (i+1) ≤ a i + (2*T+1+2)*p := by
  let H := 2*T+1
  by_cases low : a i ≤ H
  · exact Or.inl low
  right
  by_cases short : a (i+1) ≤ a i + (H+2)*p
  · exact short
  have past_move : ∀ k, ∃ t, k ≤ H → a t ≤ H ∧ diff a t = (↑((k+2)*p) : Int) := by
    intro k
    by_cases hk : k ≤ H
    · by_cases old : ∃ t, t < i ∧ diff a t = (↑((k+2)*p) : Int)
      · obtain ⟨t,ht,et⟩ := old
        refine ⟨t,fun _ => ⟨?_,et⟩⟩
        by_cases small : a t ≤ H
        · exact small
        · unfold diff at et
          have v := order w hp past miss t (Nat.lt_of_not_ge small) (k+2) (t+1)
            (by omega) (by omega)
          omega
      · have legal : Legal a i (a i+(k+2)*p) := by
          refine ⟨by have := w.positive i; omega,?_,?_⟩
          · intro t ht e
            have := order w hp past miss i (Nat.lt_of_not_ge low) (k+2) t (by omega) e
            omega
          · intro t ht e
            exact old ⟨t,ht,by omega⟩
        have f := w.best i _ legal
        unfold Earliest at f
        have v := Nat.mul_le_mul_right p (show k+2 ≤ H+2 by omega)
        omega
    · exact ⟨0,fun h => False.elim (hk h)⟩
  let t := fun k => Classical.choose (past_move k)
  have prop (k : Nat) (h : k ≤ H) :
      a (t k) ≤ H ∧ diff a (t k) = (↑((k+2)*p) : Int) :=
    Classical.choose_spec (past_move k) h
  have inj : ∀ k j, k < H+1 → j < H+1 → a (t k) = a (t j) → k = j := by
    intro k j hk hj e
    have ek := (prop k (by omega)).2
    have ej := (prop j (by omega)).2
    rw [w.simple e] at ek
    by_cases h : k < j
    · have v := Nat.mul_lt_mul_of_pos_right (show k+2 < j+2 by omega) hp
      omega
    · by_cases u : j < k
      · have v := Nat.mul_lt_mul_of_pos_right (show j+2 < k+2 by omega) hp
        omega
      · omega
  have c := capacity (fun k => a (t k)) (H+1) (List.range' 1 H) inj (by
    intro k hk
    have h := (prop k (by omega)).1
    have p' := w.positive (t k)
    exact List.mem_range'.mpr ⟨a (t k)-1,by omega,by simp; omega⟩)
  simp at c

  omega

private def label (a : Nat → Nat) (H i : Nat) :=
  if a i ≤ H then a i else H + (a (i+1) - a i)

private theorem label_inj (w : Walk a) {H i j : Nat}
    (ri : a i < a (i+1)) (rj : a j < a (j+1))
    (e : label a H i = label a H j) : i = j := by
  unfold label at e
  split at e <;> split at e
  · exact w.simple e
  · omega
  · omega
  · apply w.rainbow
    unfold diff
    omega

private theorem erase_len {l : List Nat} {x : Nat} (h : x ∈ l) :
    l.length = (l.erase x).length + 1 := by
  rw [List.length_erase_of_mem h]
  have : 0 < l.length := by cases l <;> simp_all
  omega

/-- Charge r per move. A rise uses one label, paying at most 2N+r.
A small drop uses one of r different magnitudes. Larger drops cover
their own charge. -/
private theorem budget (w : Walk a) (H r N n : Nat) (bound : n ≤ N)
    (u d : List Nat)
    (up : ∀ i, i < n → a i < a (i+1) → label a H i ∈ u)
    (down : ∀ i, i < n → a (i+1) ≤ a i → a i - a (i+1) < r → a i - a (i+1) ∈ d) :
    a n + n*r ≤ 1 + u.length*(2*N+r) + d.length*r := by
  induction n generalizing u d with
  | zero => rw [w.start, Nat.zero_mul]; omega
  | succ n ih =>
    rw [Nat.succ_mul]
    by_cases rise : a n < a (n+1)
    · have mem := up n (by omega) rise
      have b := ih (by omega) (u.erase (label a H n)) d (by
        intro i hi ri
        have ne : label a H i ≠ label a H n :=
          fun e => by have := label_inj w ri rise e; omega
        exact (List.mem_erase_of_ne ne).mpr (up i (by omega) ri))
        (fun i hi => down i (by omega))
      have h := w.height (n+1)
      have p := w.positive n
      rw [erase_len mem, Nat.succ_mul]
      omega
    by_cases small : a n - a (n+1) < r
    · have mem := down n (by omega) (by omega) small
      have b := ih (by omega) u (d.erase (a n - a (n+1)))
        (fun i hi => up i (by omega)) (by
          intro i hi ri si
          have ne : a i - a (i+1) ≠ a n - a (n+1) := by
            intro e
            have h : i = n := w.rainbow (by unfold diff; omega)
            omega
          exact (List.mem_erase_of_ne ne).mpr (down i (by omega) ri si))
      rw [erase_len mem, Nat.succ_mul _ r]
      omega
    · have b := ih (by omega) u d (fun i hi => up i (by omega))
        (fun i hi => down i (by omega))
      omega


/-- A list of K possible labels for all rises cannot last for 10K+1 moves. -/
private theorem many_rises (w : Walk a) (H K : Nat) (hk : 0 < K)
    (all : ∀ i, i < 10*K+1 → a i < a (i+1) → label a H i ≤ K) :
    False := by
  let N := 10*K+1
  have b := budget w H (4*K) N N (Nat.le_refl _) (List.range' 1 K) (List.range (4*K))
    (by
      intro i hi ri
      have h := all i hi ri
      have pos : 0 < label a H i := by
        have := w.positive i
        unfold label
        split <;> omega
      exact List.mem_range'.mpr ⟨label a H i-1,by omega,by simp; omega⟩)
    (fun _ _ _ ht => List.mem_range.mpr ht)
  have := w.positive N
  rw [List.length_range',List.length_range] at b
  have e : N * (4*K) = 40*(K*K)+4*K := by
    unfold N
    rw [Nat.succ_mul, Nat.mul_mul_mul_comm]
  have f : K*(2*N+4*K) = 24*(K*K)+2*K := by
    rw [show 2*N+4*K = 24*K+2 by unfold N; omega, Nat.mul_add,
      Nat.mul_left_comm K 24 K, Nat.mul_comm K 2]
  have g : 4*K*(4*K) = 16*(K*K) := Nat.mul_mul_mul_comm _ _ _ _
  rw [e,f,g] at b
  omega

/-- An explicit, intentionally loose bound. After T moves covering all
smaller negative magnitudes, this many moves suffice to cover -p too. -/
def advance (T p : Nat) := 10*(2*T+1 + (2*T+1+2)*p)+2

theorem Walk.cover_next (w : Walk a) (T p : Nat) (hp : 0 < p)
    (past : ∀ u, 0 < u → u < p → ∃ j, j < T ∧ diff a j = -(u : Int)) :
    ∃ i, i < advance T p ∧ diff a i = -(p : Int) := by
  by_cases hit : ∃ i, i < advance T p ∧ diff a i = -(p : Int)
  · exact hit
  let H := 2*T+1
  let K := H+(H+2)*p
  have miss : ∀ i, i ≤ 10*K+1 → diff a i ≠ -(p : Int) :=
    fun i hi e => hit ⟨i, by unfold advance; unfold K H at hi; omega, e⟩
  exfalso
  apply many_rises w H K (by unfold K H; omega)
  intro i hi ri
  have h : a i ≤ H ∨ a (i+1) ≤ a i + (H+2)*p := short_rise w hp past miss i hi ri
  unfold label K
  split <;> omega

def waiting : Nat → Nat
  | 0 => 0
  | p+1 => advance (waiting p) (p+1)

theorem Walk.cover_by (w : Walk a) (p : Nat) :
    ∀ u, 0 < u → u ≤ p → ∃ i, i < waiting p ∧ diff a i = -(u : Int) := by
  induction p with
  | zero => intro u hu le; omega
  | succ p ih =>
    intro u hu le
    rw [waiting]
    by_cases h : u = p+1
    · subst u
      exact w.cover_next _ _ hu (fun t ht lt => ih t ht (by omega))
    · obtain ⟨i,hi,ei⟩ := ih u hu (by omega)
      exact ⟨i, by unfold advance; omega, ei⟩

theorem finite_cover (p u : Nat) (hu : 0 < u) (le : u ≤ p) :
    ∃ i, i < waiting p ∧ diff sequence i = -(u : Int) :=
  sequence_walk.cover_by p u hu le

end Greedy
