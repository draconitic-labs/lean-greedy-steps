import Bounds

/-! A criterion for visiting every vertex in Kimberling's greedy sequence. -/
namespace Greedy

variable {a : Nat → Nat}

/-- Indices of the downward moves among the first n moves. -/
def falls (a : Nat → Nat) (n : Nat) : List Nat :=
  (List.range n).filter fun i => decide (a (i+1) < a i)

def dropCount (a : Nat → Nat) (n : Nat) := (falls a n).length

private theorem mem_falls {n i : Nat} :
    i ∈ falls a n ↔ i < n ∧ a (i+1) < a i := by
  simp [falls]

/-- If h is missed, every rise starting above it has an earlier
downward move of magnitude equal to the distance to h. -/
theorem Walk.charge (w : Walk a) {N h i : Nat} (pos : 0 < h)
    (missing : ∀ j, j ≤ N → a j ≠ h) (bound : i < N)
    (rise : a i < a (i+1)) (above : h < a i) :
    ∃ j, j < i ∧ diff a j = (h : Int) - a i := by
  by_cases e : ∃ j, j < i ∧ diff a j = (h : Int) - a i
  · exact e
  have l : Legal a i h :=
    ⟨pos, fun j hj => missing j (by omega), fun j hj eq => e ⟨j,hj,eq⟩⟩
  have := w.best i h l
  unfold Earliest at this
  omega

/-- Cover an initial segment of vertices using the negative differences,
the number of falls in an earlier prefix and the current sign balance. -/
theorem Walk.seen (w : Walk a) {N L h : Nat} (pos : 0 < h) (le : L ≤ N)
    (cover : ∀ u, 0 < u → u ≤ 2*L → ∃ j, j < N ∧ diff a j = -(u : Int))
    (budget : h + 2*dropCount a N ≤ N + dropCount a L) : ∃ i, i ≤ N ∧ a i = h := by
  by_cases visit : ∃ i, i ≤ N ∧ a i = h
  · exact visit
  have miss : ∀ j, j ≤ N → a j ≠ h := fun j hj e => visit ⟨j,hj,e⟩
  let late := (List.range' L (N-L)).filter fun i => decide (a (i+1) < a i)
  have split : dropCount a L + late.length = dropCount a N := by
    have eq : List.range N = List.range L ++ List.range' L (N-L) := by
      rw [List.range'_eq_map_range, ← List.range_add, Nat.add_sub_of_le le]
    unfold dropCount falls
    rw [eq,List.filter_append,List.length_append]
  let values := (List.range' 1 (h-1)) ++
    (falls a N).map (fun j => h + (a j - a (j+1))) ++ late.map a
  have incl : (List.range N).map a ⊆ values := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have ii := List.mem_range.mp hi
    have ne := miss i (by omega)
    by_cases small : a i < h
    · have := w.positive i
      exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
        (List.mem_range'.mpr ⟨a i-1,by omega,by simp; omega⟩))))
    by_cases skip : L ≤ i ∧ a (i+1) < a i
    · apply List.mem_append.mpr
      right
      refine List.mem_map.mpr ⟨i,?_,rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨i-L,by omega,by simp; omega⟩,
        decide_eq_true skip.2⟩
    have claim : ∃ j, j < N ∧ diff a j = (h : Int) - a i := by
      by_cases early : i < L
      · have := w.height i
        obtain ⟨j,hj,e⟩ := cover (a i-h) (by omega) (by omega)
        exact ⟨j,hj,by omega⟩
      have neq : a i ≠ a (i+1) := fun e => by have := w.simple e; omega
      obtain ⟨j,hj,e⟩ := w.charge pos miss ii (by omega) (by omega)
      exact ⟨j,by omega,e⟩
    obtain ⟨j,hj,e⟩ := claim
    unfold diff at e
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨j,mem_falls.mpr ⟨hj,by omega⟩,by change h + (a j - a (j+1)) = a i; omega⟩))))
  have nd : ((List.range N).map a).Nodup :=
    List.Pairwise.map a (fun _ _ neq e => neq (w.simple e)) List.nodup_range
  have count := nd.length_le_of_subset incl
  simp only [values, List.length_map, List.length_range, List.length_append,
    List.length_range'] at count
  change N ≤ h-1 + dropCount a N + late.length at count
  omega

private theorem sum_erase {l : List Nat} {x : Nat} (mem : x ∈ l) :
    (l.erase x).sum + x = l.sum := by
  induction l with
  | nil => simp at mem
  | cons y l ih =>
    by_cases e : y = x
    · subst y
      simp [Nat.add_comm]
    have hx : x ∈ l := by simp [Ne.symm e] at mem; exact mem
    rw [List.erase_cons_tail (by simpa using e),List.sum_cons,List.sum_cons,
        Nat.add_assoc,ih hx]

private theorem range_sum (r : Nat) : 2 * (List.range r).sum + r = r*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.sum_append, Nat.succ_mul r (r+1), Nat.mul_succ r r]
    simp only [List.sum_cons,List.sum_nil]
    omega

/-- Every rise contributes its length towards a charge r. A rise shorter
than r draws the difference from a list of distinct allowances. -/
private theorem charge_length (w : Walk a) (N r n : Nat) (bound : n ≤ N)
    (l : List Nat)
    (room : ∀ i, i < n → a i < a (i+1) → a (i+1) < a i + r →
      r - (a (i+1) - a i) ∈ l) :
    1 + n*r ≤ a n + dropCount a n * (2*N+r) + l.sum := by
  induction n generalizing l with
  | zero => rw [w.start, Nat.zero_mul]; omega
  | succ n ih =>
    rw [Nat.succ_mul]
    have neq : a n ≠ a (n+1) := fun e => by have := w.simple e; omega
    by_cases drop : a (n+1) < a n
    · have eq : dropCount a (n+1) = dropCount a n + 1 := by
        simp [dropCount,falls,List.range_succ,drop]
      rw [eq,Nat.succ_mul]
      have b := ih (by omega) l (fun i hi => room i (by omega))
      have := w.height n
      omega
    have eq : dropCount a (n+1) = dropCount a n := by simp [dropCount,falls,List.range_succ,drop]
    rw [eq]
    by_cases small : a (n+1) < a n + r
    · have mem := room n (by omega) (by omega) small
      have b := ih (by omega) (l.erase (r - (a (n+1) - a n))) (by
        intro i hi ri si
        have ne : r - (a (i+1) - a i) ≠ r - (a (n+1) - a n) := by
          intro e
          have := w.rainbow (a₁ := i) (a₂ := n) (by unfold diff; omega)
          omega
        exact (List.mem_erase_of_ne ne).mpr (room i (by omega) ri si))
      have := sum_erase mem
      omega
    have b := ih (by omega) l (fun i hi => room i (by omega))
    omega

/-- At least one sixth of the moves in a prefix of length 6k are drops. -/
theorem Walk.fall_count (w : Walk a) (k : Nat) : k ≤ dropCount a (6*k) := by
  by_cases big : k ≤ dropCount a (6*k)
  · exact big
  have b := charge_length w (6*k) (5*k) (6*k) (Nat.le_refl _) (List.range (5*k))
    (fun i _ _ _ => List.mem_range.mpr (by omega))
  have use := Nat.mul_le_mul_right (17*k)
    (show dropCount a (6*k)+1 ≤ k from by omega)
  rw [Nat.succ_mul, Nat.mul_left_comm k 17 k] at use
  rw [show 2*(6*k)+5*k = 17*k by omega,
    show 6*k*(5*k) = 30*(k*k) from Nat.mul_mul_mul_comm _ _ _ _] at b
  have s := range_sum (5*k)
  rw [show 5*k*(5*k) = 25*(k*k) from Nat.mul_mul_mul_comm _ _ _ _] at s
  have := w.height (6*k)
  omega

/-- A practical finite test. The first N moves include every drop of
size at most 12k. Each extra drop over rises costs one guaranteed vertex. -/
theorem Walk.seen_by (w : Walk a) {k N h : Nat} (pos : 0 < h) (le : 6*k ≤ N)
    (cover : ∀ u, 0 < u → u ≤ 12*k → ∃ j, j < N ∧ diff a j = -(u : Int))
    (bal : h + 2*dropCount a N ≤ N + k) : ∃ i, i ≤ N ∧ a i = h := by
  apply w.seen pos le
  · exact fun u hu bu => cover u hu (by omega)
  · have := w.fall_count k
    omega

/-- A permanently missing vertex forces an excess of falls over rises
that tends to infinity, with an explicit time for each threshold. -/
theorem Walk.excess (w : Walk a) {h : Nat} (pos : 0 < h) (miss : ∀ i, a i ≠ h)
    (b N : Nat) (late : 6*(b+h) + waiting (12*(b+h)) ≤ N) :
    N + b < 2*dropCount a N := by
  by_cases big : N + b < 2*dropCount a N
  · exact big
  obtain ⟨i,_,e⟩ := w.seen_by (k := b+h) (N := N) pos (by omega) (by
    intro u hu le
    obtain ⟨j,hj,eq⟩ := w.cover_by _ u hu le
    exact ⟨j,by omega,eq⟩) (by omega)
  exact (miss i e).elim

/-- For Kimberling's infinite walk it suffices to find a fixed bound
on the excess of falls along some unbounded sequence of prefix lengths. -/
theorem visits_all_of_balance
    (bal : ∃ b : Nat, ∀ t : Nat, ∃ N, t ≤ N ∧ 2*dropCount sequence N ≤ N+b)
    (h : Nat) (pos : 0 < h) : ∃ i, sequence i = h ∧ ∀ j, sequence j = h → j = i := by
  obtain ⟨b, hb⟩ := bal
  obtain ⟨N,late,le⟩ := hb (6*(b+h) + waiting (12*(b+h)))
  by_cases done : ∃ i, sequence i = h
  · obtain ⟨i,hi⟩ := done
    exact ⟨i,hi,fun _ e => sequence_walk.simple (e.trans hi.symm)⟩
  have := sequence_walk.excess pos (fun i eq => done ⟨i,eq⟩) b N late
  omega

end Greedy
